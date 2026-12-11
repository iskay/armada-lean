-- ABOUTME: Can-happen statements for the CCTP model: the guarded actions really occur on the honest machine.
-- ABOUTME: A local transact, an atomic unshield, and a full cross-chain unshield round trip, with sound proofs and ceremony keys.
/-
  ArmadaLean.Cctp.CanHappen — statement batch 3, can-happen.

  Design record: model sheet v2.1 §6 stage C and §15; statement batch 3, approved by Butters
  2026-12-11 (`.context/phase3/batch3-statements.md`). The safety statements of stage C
  (`no_double_spend`, `usdc_solvent`, the bindings) would hold vacuously if the guarded actions
  never happened; these show each happens in a reachable state of the honest machine.
-/
import ArmadaLean.Cctp.Binding
import ArmadaLean.Cctp.Invariants
import ArmadaLean.Types.Reachable

namespace ArmadaLean.Cctp

/-- **An atomic unshield can happen.** Some reachable state of the honest machine, with sound
    proofs, accepts an atomic cross-chain unshield (TransactModule.sol:116-277). -/
theorem atomic_unshield_can_happen :
    ∃ (C : SoundCrypto) (σ : ReachableState (system C.crypto honest)) (a : AcceptedAtomic C.crypto),
      a.s = σ.state.hub.current := by
  sorry

/-- **A local transact can happen.** Some reachable state of the honest machine, with sound
    proofs, accepts a local transact batch with an unshield (TransactModule.sol:43-98). -/
theorem local_transact_can_happen :
    ∃ (C : SoundCrypto) (σ : ReachableState (system C.crypto honest)) (caller : Term)
      (txs : List (HubTx C.crypto)) (dec : List (Option CommitmentPreimage)) (s' : HubChain),
      σ.state.hub.current.Step honest σ.state.ctx (.localTransact caller txs dec) s' ∧
        ∃ tx ∈ txs, tx.kind ≠ .none := by
  sorry

/-- **A cross-chain unshield can complete.** Some reachable state of the honest machine, with
    sound proofs, holds a burn an accepted atomic unshield created, and a relay of that burn on
    its destination client raises the final recipient's USDC (TransactModule.sol:116-277;
    PrivacyPoolClient.sol:245-331). -/
theorem cross_chain_unshield_can_complete :
    ∃ (C : SoundCrypto) (σ : ReachableState (system C.crypto honest)) (a : AcceptedAtomic C.crypto),
      a.burn ∈ σ.state.hub.current.burns ∧
      ∃ c, σ.state.clients a.d = some c ∧ ∃ (rt : Term) (att : Attestation) (s' : ClientChain),
        att.msg = .burn a.burn ∧ c.current.Relay σ.state.iris σ.state.now rt att s' ∧
        c.current.ledger.balance c.current.client.usdc a.recipient <
          s'.ledger.balance c.current.client.usdc a.recipient := by
  sorry

end ArmadaLean.Cctp
