-- ABOUTME: The hub pool's invariants in the CCTP model, and the refinement lemma that ties ghost bookkeeping to proofs.
-- ABOUTME: Under sound proofs and the ceremony key of a transaction's shape, the notes it removes are exactly those it spends.
/-
  ArmadaLean.Cctp.Invariants — the pool invariants and `cctp_inputs_live`.

  Design record: model sheet v2.1 §6 stage A, statement batch 1 (approved by Butters
  2026-11-17, `.context/phase3/batch1-statements.md`). The hub's transact steps never see a
  private witness: they remove from the ghost live set every note whose nullifier a
  transaction publishes (`SpentBy`, `ArmadaLean.Cctp.HubTransact`). `cctp_inputs_live` says
  that under sound proofs and the ceremony key of the transaction's own shape, those are
  exactly the notes a real witness spends, and all of them were live. Stage C's solvency and
  no-double-spend statements stand on it.

  The invariants are the trunk's `RootsOfPrefixes` and `LeafLiveOrSpent` (armada-lean
  `f16c29b`, `PoolSafety.lean:545,2000`), restated over this model's user keys, and PR #1's
  `LiveSpentInvariant`.
-/
import ArmadaLean.Cctp.System
import ArmadaLean.PoolSafety

namespace ArmadaLean.Cctp

/-- Every root in a tree's history is the Merkle root of a prefix of that tree's leaves. -/
structure RootsOfPrefixes (s : PoolState) : Prop where
  roots : ∀ tn r, r ∈ s.rootsAt' tn → ∃ ls, ls <+: s.leavesAt' tn ∧ r = treeRoot TreeDepth ls

/-- Every leaf that holds a note's commitment is live at its position, or that note's own
    nullifier is spent in its tree. -/
structure LeafLiveOrSpent (s : PoolState) : Prop where
  leaf : ∀ tn pos pre, (s.leavesAt' tn)[pos]? = some (hashCommitment pre) →
    ((tn, pos), pre) ∈ s.live pre.token ∨
      ∃ nk, UserKey pre nk ∧ nullifier (Term.val nk) pos ∈ s.spent tn

/-- The hub pool's invariants: roots of prefixes, every note leaf live or spent, and
    `LiveSpentInvariant` (a live note's nullifier is never spent; positions in range and
    unique across tokens; no duplicates). -/
structure PoolInvariants (s : PoolState) : Prop where
  roots : RootsOfPrefixes s
  leaves : LeafLiveOrSpent s
  liveSpent : LiveSpentInvariant s

/-- Cryptography whose ceremony keys are sound (`Crypto.Sound`): a type, so that statements
    under sound proofs take one parameter rather than repeat a hypothesis. -/
structure SoundCrypto where
  crypto : Crypto
  sound : crypto.Sound

/-- A transaction the hub accepts under the ceremony key of its own shape, against a pool that
    satisfies the invariants, with its nullification: the pool before and after, the key
    registry, the caller, and the evidence that validation and nullification succeed. -/
structure CeremonyAccepted (C : SoundCrypto) where
  ps : PoolState
  inv : PoolInvariants ps
  keys : Shape → Option VKey
  caller : Term
  tx : HubTx C.crypto
  valid : tx.Valid ps keys caller
  key : keys tx.shape = some (.ceremony tx.shape)
  ps' : PoolState
  nullified : nullifyTx ps tx = some ps'

/-- **Refinement.** Take a pool that satisfies the invariants and a transaction the hub accepts
    against it under the ceremony key of the transaction's own shape, with sound proofs. Then a
    real witness satisfying the circuit's core constraints stands behind the proof, every note
    it spends is live in the pool, and the hub's nullification removes exactly those notes from
    the live set: nothing else in that token, nothing in any other token
    (TransactModule.sol:293-411; Transact.circom:61-113). Stated over any pool with the
    invariants, so it also covers the later transactions of a batch, which are validated on
    intermediate pools. -/
theorem cctp_inputs_live (C : SoundCrypto) (a : CeremonyAccepted C) :
    ∃ w : TransactWitness a.tx.shape.nullifiers a.tx.shape.commitments,
      TransactCore C.crypto.sigOK w a.tx.pub ∧
      (∃ rest, removeAll (a.ps.live w.token) (transactSpentPositions a.tx.bp.treeNumber w) = some rest ∧
        a.ps'.live w.token = rest) ∧
      ∀ t, t ≠ w.token → a.ps'.live t = a.ps.live t := by
  sorry

end ArmadaLean.Cctp
