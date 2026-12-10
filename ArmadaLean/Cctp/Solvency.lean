-- ABOUTME: Stage C's headline safety results for the CCTP model: the hub pool is solvent in USDC, and no note is spent twice.
-- ABOUTME: Both hold on the honest machine (ceremony keys, honest Circle links, wired hub) under sound proofs.
/-
  ArmadaLean.Cctp.Solvency — statement batch 2.

  Design record: model sheet v2.1 §6 stage C and §15; statement batch 2, approved by Butters
  2026-12-09 (`.context/phase3/batch2-statements.md`). The honest machine `system C.crypto honest`
  admits only ceremony keys in their own slots, Circle links remote tokens only to the chain's
  USDC, and the hub is wired to Circle (`HubChain.Wired`); every other owner power stays
  adversarial. The rest of stage C is statement batch 3. `usdc_solvent`'s proof is in
  `ArmadaLean.Cctp.UsdcSlack`.
-/
import ArmadaLean.Cctp.UsdcSlack

namespace ArmadaLean.Cctp

/-- **USDC solvency.** On the honest machine, with sound proofs, in every reachable state, the
    value of the hub pool's live USDC notes is at most the USDC the pool holds: an inbound shield
    credits what Circle minted less the fees paid from it (ShieldModule.sol:101-140), a local shield
    pulls before it credits (ShieldModule.sol:45-90), a transact removes exactly the notes it spends
    and adds back their value less its payout (TransactModule.sol:43-98), and an atomic unshield
    burns exactly what it removes (TransactModule.sol:116-277). -/
theorem usdc_solvent (C : SoundCrypto) (σ : ReachableState (system C.crypto honest)) :
    σ.state.hub.current.usdcNotes ≤
      σ.state.hub.current.ledger.balance σ.state.hub.current.hub.usdc σ.state.hub.current.hub.self := by
  obtain ⟨hs, hp⟩ := hub_log_solvent C σ
  have h : Slack 0 σ.state.hub.current := by
    unfold Chain.current
    cases hl : σ.state.hub.pending.getLast? with
    | none => simpa using hs.2
    | some x => simpa using (hp x (List.mem_of_getLast? hl)).2
  unfold Slack at h
  simpa using h

/-- **No double spend.** On the honest machine, with sound proofs, in every reachable state, any
    transaction the hub would accept spends distinct notes, each live, and afterwards none of them
    is live and each one's nullifier is spent (TransactModule.sol:293-411; Transact.circom:61-113).
    A later transaction spends only live notes (`cctp_inputs_live`, `hub_pool_invariants`), so no
    note is spent twice. -/
theorem no_double_spend (C : SoundCrypto) (σ : ReachableState (system C.crypto honest)) :
    let s := σ.state.hub.current
    ∀ (caller : Term) (tx : HubTx C.crypto) (ps' : PoolState),
      tx.Valid s.hub.pool s.hub.verificationKeys caller → nullifyTx s.hub.pool tx = some ps' →
      ∃ w : TransactWitness tx.shape.nullifiers tx.shape.commitments,
        (transactSpentPositions tx.bp.treeNumber w).Nodup ∧
        (∀ e ∈ transactSpentPositions tx.bp.treeNumber w,
          e ∈ s.hub.pool.live w.token ∧ e ∉ ps'.live w.token ∧
          ∀ nk, UserKey e.2 nk → nullifier (Term.val nk) e.1.2 ∈ ps'.spent e.1.1) := by
  intro s caller tx ps' hValid hNull
  have hI : HubInv s := by
    obtain ⟨hs, hp⟩ := hub_log_invariant C σ
    show HubInv σ.state.hub.current
    unfold Chain.current
    cases hl : σ.state.hub.pending.getLast? with
    | none => simpa using hs
    | some x => simpa using hp x (List.mem_of_getLast? hl)
  obtain ⟨-, -, -, -, -, k, hk, -⟩ := id hValid
  have hKey := hI.keys _ _ hk
  rw [hKey.1] at hk
  obtain ⟨w, hC, hlive, hmatch, spent', hMark, hps'⟩ :=
    nullify_core C ⟨s.hub.pool, hI.pool, _, caller, tx, hValid, hk, ps', hNull⟩
  simp only at hps'
  obtain ⟨hpw, -⟩ := owned_no_double_spend hMark
  have hne := ofFn_pairwise_ne_any tx.pub.nullifiers hpw
  have hMarkMem : ∀ x ∈ List.ofFn tx.pub.nullifiers, x ∈ spent' := by
    have gen : ∀ {s₀ s₁ : NullifierSet} {ns : List Term}, markSpent s₀ ns = some s₁ → ∀ x ∈ ns, x ∈ s₁ := by
      intro s₀ s₁ ns h
      induction ns generalizing s₀ with
      | nil => intro x hx; cases hx
      | cons n ns ih =>
        simp only [markSpent] at h
        split at h
        · cases h
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · have keep : ∀ {s₂ s₃ : NullifierSet} {ms : List Term}, markSpent s₂ ms = some s₃ →
                ∀ y ∈ s₂, y ∈ s₃ := by
              intro s₂ s₃ ms hm
              induction ms generalizing s₂ with
              | nil => simp only [markSpent, Option.some.injEq] at hm; subst hm; exact fun y hy => hy
              | cons m ms ih2 =>
                simp only [markSpent] at hm
                split at hm
                · cases hm
                · exact fun y hy => ih2 hm y (List.mem_cons_of_mem _ hy)
            exact keep h _ List.mem_cons_self
          · exact ih h x hx
    exact gen hMark
  refine ⟨w, ?_, ?_⟩
  · refine ofFn_nodup_of_ne_any _ fun i j hij heq => hne i j hij ?_
    rw [hC.nullifiers i, hC.nullifiers j]
    simp only [Prod.mk.injEq] at heq
    rw [heq.1.2]
  · intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    have hsb : SpentBy tx.bp.treeNumber (List.ofFn tx.pub.nullifiers) (inputEntry tx.bp.treeNumber w i) :=
      ⟨rfl, w.nullifyingKey, ⟨w.publicKey, w.randomIn i, rfl⟩, List.mem_ofFn.mpr ⟨i, hC.nullifiers i⟩⟩
    refine ⟨hlive i, ?_, ?_⟩
    · rw [hps']
      intro hm
      have hf := (List.mem_filter.mp hm).2
      simp only [decide_eq_true_eq] at hf
      exact hf hsb
    · intro nk ⟨pk, r, hnpk⟩
      have hmpk := (Term.hash2_inj hnpk).1
      have hk' : Term.val nk = Term.val w.nullifyingKey := (Term.hash3_inj hmpk).2.2.symm
      rw [hps']
      show nullifier (Term.val nk) (w.leavesIndices i) ∈
        (if tx.bp.treeNumber = tx.bp.treeNumber then spent' else s.hub.pool.spent tx.bp.treeNumber)
      rw [if_pos rfl, hk', ← hC.nullifiers i]
      exact hMarkMem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

end ArmadaLean.Cctp
