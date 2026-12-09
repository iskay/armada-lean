-- ABOUTME: Stage C's headline safety results for the CCTP model: the hub pool is solvent in USDC, and no note is spent twice.
-- ABOUTME: Both hold on the honest machine (ceremony keys, honest Circle links, wired hub) under sound proofs.
/-
  ArmadaLean.Cctp.Solvency — statement batch 2.

  Design record: model sheet v2.1 §6 stage C and §15; statement batch 2, approved by Butters
  2026-12-09 (`.context/phase3/batch2-statements.md`). The honest machine `system C.crypto honest`
  admits only ceremony keys in their own slots, Circle links remote tokens only to the chain's
  USDC, and the hub is wired to Circle (`HubChain.Wired`); every other owner power stays
  adversarial. The rest of stage C is statement batch 3.
-/
import ArmadaLean.Cctp.HubInvariant

namespace ArmadaLean.Cctp

/-- The value of the hub pool's live USDC notes. -/
def HubChain.usdcNotes (s : HubChain) : Nat :=
  ((s.hub.pool.live ⟨s.hub.usdc⟩).map (·.2.value)).sum

/-- **USDC solvency.** On the honest machine, with sound proofs, in every reachable state, the
    value of the hub pool's live USDC notes is at most the USDC the pool holds: an inbound shield
    credits what Circle minted less the fees paid from it (ShieldModule.sol:101-140), a local shield
    pulls before it credits (ShieldModule.sol:45-90), a transact removes exactly the notes it spends
    and adds back their value less its payout (TransactModule.sol:43-98), and an atomic unshield
    burns exactly what it removes (TransactModule.sol:116-277). -/
theorem usdc_solvent (C : SoundCrypto) (σ : ReachableState (system C.crypto honest)) :
    σ.state.hub.current.usdcNotes ≤
      σ.state.hub.current.ledger.balance σ.state.hub.current.hub.usdc σ.state.hub.current.hub.self := by
  sorry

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
  sorry

end ArmadaLean.Cctp
