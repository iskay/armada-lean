-- ABOUTME: The atomic cross-chain unshield's binding: what a proof's public inputs pin down, and which path may pay it.
-- ABOUTME: A relayer cannot redirect an atomic unshield, a NORMAL proof cannot pay out on both paths, and the free nonce is inert.
/-
  ArmadaLean.Cctp.Binding — the stage B pilot statements, and the unbound `uniqueNonce`.

  Design record: model sheet v2.1 §6 stage B, statement batch 1 (approved by Butters
  2026-11-17, `.context/phase3/batch1-statements.md`); `uniqueNonce_irrelevant` is statement
  batch 3 (approved by Butters 2026-12-11, `.context/phase3/batch3-statements.md`). All three
  statements are about the hub's step relations themselves, so they hold in every hub state,
  reachable or not, and under every verification key: they say what a given proof's inputs pin
  down, not whether proofs are honest (forgery belongs to stages C and E).
-/
import ArmadaLean.Cctp.HubTransact

namespace ArmadaLean.Cctp

/-- An atomic cross-chain unshield the hub accepted: the step with every argument (`burn` is the
    burn it creates), and the evidence that the hub's checks pass. -/
structure AcceptedAtomic (C : Crypto) where
  s : HubChain
  s' : HubChain
  caller : Term
  txOrigin : Term
  tx : HubTx C
  d : Domain
  recipient : Term
  maxFee : Nat
  uniqueNonce : Term
  burn : BurnRecord
  decoded : List (Option CommitmentPreimage)
  accepted : s.AtomicUnshield caller txOrigin tx d recipient maxFee uniqueNonce burn decoded s'

/-- An accepted atomic unshield of the NORMAL type. -/
structure AcceptedAtomicNormal (C : Crypto) extends AcceptedAtomic C where
  normal : tx.kind = .normal

/-- A local NORMAL unshield the hub paid out: a valid transaction of the NORMAL type, by
    `caller`, and its payout. -/
structure LocalNormalPayout (C : Crypto) where
  s : HubChain
  s' : HubChain
  F : Frame
  caller : Term
  tx : HubTx C
  normal : tx.kind = .normal
  valid : tx.Valid s.hub.pool s.hub.verificationKeys caller
  paid : s.PayOut F tx s'

/-- **Atomic binding.** An atomic cross-chain unshield's destination domain, final recipient,
    `maxFee` and amount are fixed by its proof's public inputs: two accepted atomic unshields
    whose proofs carry the same bound-parameters hash burn toward the same domain, for the same
    recipient, with the same `maxFee` and amount (TransactModule.sol:116-277;
    CCTPBindingLib.sol:33-39). A relayer holding a user's proof cannot redirect it. The
    `uniqueNonce` is not bound (finding CB-16), and the statement does not claim it is. -/
theorem atomic_binding {C : Crypto} (a₁ a₂ : AcceptedAtomic C)
    (hSame : a₁.tx.pub.boundParamsHash = a₂.tx.pub.boundParamsHash) :
    a₁.burn.dest = a₂.burn.dest ∧ a₁.recipient = a₂.recipient ∧
      a₁.burn.body.maxFee = a₂.burn.body.maxFee ∧ a₁.burn.body.amount = a₂.burn.body.amount := by
  obtain ⟨-, -, -, -, hK₁, -, -, -, -, hA₁, -, hV₁, -, -, -, -, -, -, -, hD₁, -, -, hB₁, -⟩ := a₁.accepted
  obtain ⟨-, -, -, -, hK₂, -, -, -, -, hA₂, -, hV₂, -, -, -, -, -, -, -, hD₂, -, -, hB₂, -⟩ := a₂.accepted
  obtain ⟨-, -, -, hH₁, hU₁, -⟩ := hV₁
  obtain ⟨-, -, -, hH₂, hU₂, -⟩ := hV₂
  rw [if_neg hK₁] at hU₁
  rw [if_neg hK₂] at hU₂
  obtain ⟨-, -, -, hBU₁, -⟩ := hU₁
  obtain ⟨-, -, -, hBU₂, -⟩ := hU₂
  have hbp : a₁.tx.bp = a₂.tx.bp := hashBoundParams_inj (hH₁.symm.trans (hSame.trans hH₂))
  have hbind : cctpBinding a₁.recipient a₁.d a₁.maxFee = cctpBinding a₂.recipient a₂.d a₂.maxFee :=
    hA₁.symm.trans ((congrArg BoundParams.adaptParams hbp).trans hA₂)
  simp only [cctpBinding, Term.keccak, Term.hash.injEq, List.cons.injEq, Term.val.injEq,
    true_and, and_true] at hbind
  obtain ⟨hr, hd, hm⟩ := hbind
  have hv : a₁.tx.note.value = a₂.tx.note.value := by
    have := hBU₁.symm.trans ((congrArg BoundParams.unshield hbp).trans hBU₂)
    simp only [Option.some.injEq, Unshield.mk.injEq] at this
    exact this.2
  refine ⟨?_, hr, ?_, ?_⟩
  · rw [hD₁, hD₂]; cases h₁ : a₁.d; cases h₂ : a₂.d; simp_all
  · rw [hB₁, hB₂]; exact hm
  · rw [hB₁, hB₂]; exact hv

/-- **No cross-path replay.** An accepted NORMAL atomic unshield and a NORMAL local payout on
    the same pool never share bound parameters: the atomic path binds the pool itself as the
    unshield's note key (TransactModule.sol:192-195, whole word), and a local payout refuses
    the pool (TransactModule.sol:431). So a NORMAL proof accepted on one path cannot pay out on
    the other. REDIRECT proofs bind the submitter's own address, so the same submitter may take
    them either way, and they are excluded. -/
theorem no_cross_path_replay {C : Crypto} (a : AcceptedAtomicNormal C) (l : LocalNormalPayout C)
    (hPool : l.s.hub.self = a.s.hub.self) : l.tx.bp ≠ a.tx.bp := by
  intro hbp
  obtain ⟨-, -, -, -, hK₁, -, -, -, -, -, hNpk₁, hV₁, -⟩ := a.accepted
  obtain ⟨-, -, -, -, hU₁, -⟩ := hV₁
  obtain ⟨-, -, -, -, hU₂, -⟩ := l.valid
  rw [if_neg hK₁] at hU₁
  rw [if_neg (by rw [l.normal]; decide)] at hU₂
  obtain ⟨-, -, -, hBU₁, -⟩ := hU₁
  obtain ⟨-, -, -, hBU₂, -⟩ := hU₂
  have h := hBU₂.symm.trans ((congrArg BoundParams.unshield hbp).trans hBU₁)
  simp only [Option.some.injEq, Unshield.mk.injEq, HubTx.hashedNpk, a.normal, l.normal, reduceCtorEq,
    if_false] at h
  exact l.paid.1 (by rw [h.1, hNpk₁, hPool])

/-- **The `uniqueNonce` is irrelevant on chain.** The relayer of an accepted atomic unshield
    may put any `uniqueNonce` in its burn (TransactModule.sol:251-253; CCTPTypes.sol:59-66):
    every choice is accepted and leaves the same hub state, ledger and events; only the nonce
    echoed in the burn's hook data differs. Its one effect is off-chain delivery matching
    (finding CB-16). -/
theorem uniqueNonce_irrelevant {C : Crypto} (a : AcceptedAtomic C) (n : Term) :
    ∃ s'', a.s.AtomicUnshield a.caller a.txOrigin a.tx a.d a.recipient a.maxFee n
        { a.burn with body := { a.burn.body with hookData := .unshield ⟨a.recipient, n⟩ },
                      maxFee_lt := a.burn.maxFee_lt } a.decoded s'' ∧
      s''.hub = a.s'.hub ∧ s''.ledger = a.s'.ledger ∧ s''.events = a.s'.events := by
  sorry

end ArmadaLean.Cctp
