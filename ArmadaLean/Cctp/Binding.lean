-- ABOUTME: The atomic cross-chain unshield's binding: what a proof's public inputs pin down, and which path may pay it.
-- ABOUTME: A relayer cannot redirect an atomic unshield, and a NORMAL proof cannot pay out on both paths.
/-
  ArmadaLean.Cctp.Binding — the stage B pilot statements.

  Design record: model sheet v2.1 §6 stage B, statement batch 1 (approved by Butters
  2026-11-17, `.context/phase3/batch1-statements.md`). Both statements are about the hub's
  step relations themselves, so they hold in every hub state, reachable or not, and under every
  verification key: they say what a given proof's inputs pin down, not whether proofs are
  honest (forgery belongs to stages C and E).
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
  sorry

/-- **No cross-path replay.** An accepted NORMAL atomic unshield and a NORMAL local payout on
    the same pool never share bound parameters: the atomic path binds the pool itself as the
    unshield's note key (TransactModule.sol:192-195, whole word), and a local payout refuses
    the pool (TransactModule.sol:431). So a NORMAL proof accepted on one path cannot pay out on
    the other. REDIRECT proofs bind the submitter's own address, so the same submitter may take
    them either way, and they are excluded. -/
theorem no_cross_path_replay {C : Crypto} (a : AcceptedAtomicNormal C) (l : LocalNormalPayout C)
    (hPool : l.s.hub.self = a.s.hub.self) : l.tx.bp ≠ a.tx.bp := by
  sorry

end ArmadaLean.Cctp
