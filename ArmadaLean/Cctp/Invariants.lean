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
import Mathlib.Data.List.OfFn

namespace ArmadaLean.Cctp

open Classical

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

/-! ### List and record helpers -/

/-- The flat public-input list determines the public record of a given shape. -/
theorem PublicInputs.ofTransact_inj {N M : Nat} {p q : TransactPublic N M}
    (h : PublicInputs.ofTransact p = PublicInputs.ofTransact q) : p = q := by
  simp only [PublicInputs.ofTransact, List.cons.injEq] at h
  obtain ⟨hr, hb, ha⟩ := h
  have hl : (List.ofFn p.nullifiers).length = (List.ofFn q.nullifiers).length := by simp
  obtain ⟨hn, hc⟩ := List.append_inj ha hl
  cases p; cases q
  simp only [TransactPublic.mk.injEq]
  exact ⟨hr, hb, List.ofFn_inj.mp hn, List.ofFn_inj.mp hc⟩

/-- A list of pairwise distinct values from `List.ofFn f` has `f` injective on indices. -/
theorem ofFn_pairwise_ne_any {α : Type} {N : Nat} (f : Fin N → α)
    (h : (List.ofFn f).Pairwise (· ≠ ·)) : ∀ i j : Fin N, i ≠ j → f i ≠ f j := by
  rw [List.pairwise_iff_getElem] at h
  intro i j hij
  rcases Nat.lt_or_gt_of_ne (fun heq => hij (Fin.ext heq)) with hlt | hlt
  · have := h i j (by simp) (by simp) hlt
    simpa using this
  · have := h j i (by simp) (by simp) hlt
    intro e
    exact this (by simpa using e.symm)

/-- `List.ofFn f` has no duplicates when `f` is injective on indices. -/
theorem ofFn_nodup_of_ne_any {α : Type} {N : Nat} (f : Fin N → α)
    (h : ∀ i j : Fin N, i ≠ j → f i ≠ f j) : (List.ofFn f).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  apply h
  intro heq
  have := congrArg Fin.val heq
  simp only at this
  omega

/-- A `getD` lookup that returns a value other than the default found that value at the
    index. -/
theorem getElem?_eq_some_of_getD {α : Type} (l : List α) (i : Nat) (d : α)
    (hne : l.getD i d ≠ d) : l[i]? = some (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD] at hne ⊢
  cases hl : l[i]? with
  | none => rw [hl] at hne; exact absurd rfl hne
  | some y => rfl

/-! ### The refinement lemma -/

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
  have removeAll_eq_filter : ∀ {α : Type} [DecidableEq α] {pool wanted rest : List α},
      pool.Nodup → removeAll pool wanted = some rest →
        rest = pool.filter (fun x => decide (x ∉ wanted)) := by
    intro α _ pool wanted rest hpool h
    induction wanted generalizing pool with
    | nil => simp only [removeAll, Option.some.injEq] at h; subst h; simp
    | cons n ns ih =>
      simp only [removeAll] at h
      split at h
      · rw [ih (hpool.erase n) h, List.Nodup.erase_eq_filter hpool, List.filter_filter]
        congr 1; funext x
        by_cases hxn : x = n <;> simp [hxn]
      · cases h
  obtain ⟨-, -, hRoot, -, -, k, hk, hver⟩ := a.valid
  rw [a.key] at hk
  cases hk
  obtain ⟨pub, w, hpub, hC⟩ := C.sound _ _ _ hver
  obtain rfl : pub = a.tx.pub := PublicInputs.ofTransact_inj hpub
  obtain ⟨hroots⟩ := a.inv.roots
  obtain ⟨hleaves⟩ := a.inv.leaves
  obtain ⟨_, ih2, _, _, ih5⟩ := a.inv.liveSpent
  have hN := a.nullified
  simp only [nullifyTx, Option.map_eq_some_iff] at hN
  obtain ⟨spent', hMark, hps'⟩ := hN
  obtain ⟨hpw, hfresh⟩ := owned_no_double_spend hMark
  have hne := ofFn_pairwise_ne_any a.tx.pub.nullifiers hpw
  set tn := a.tx.bp.treeNumber with htn
  -- every input of the witness is live
  have hlive : ∀ i, ((tn, w.leavesIndices i),
      (⟨npk (masterPublicKey w.publicKey w.nullifyingKey) (w.randomIn i), w.token, w.valueIn i⟩ :
        CommitmentPreimage)) ∈ a.ps.live w.token := by
    intro i
    obtain ⟨ls, ⟨tl, htl⟩, hr⟩ := hroots tn _ hRoot
    have hm := hC.merkle i
    rw [hr] at hm
    have hget := MerkleProof.opens_treeRoot hm
    have hsome := getElem?_eq_some_of_getD ls _ emptyLeaf (by
      rw [hget]
      exact Ne.symm (emptyLeaf_ne_hashCommitment ⟨npk (masterPublicKey w.publicKey w.nullifyingKey)
        (w.randomIn i), w.token, w.valueIn i⟩))
    rw [hget] at hsome
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hsome
    have hleaf : (a.ps.leavesAt' tn)[w.leavesIndices i]? = some (hashCommitment
        ⟨npk (masterPublicKey w.publicKey w.nullifyingKey) (w.randomIn i), w.token,
          w.valueIn i⟩) := by
      rw [← htl, List.getElem?_append_left hlt]
      exact hsome
    rcases hleaves tn _ _ hleaf with hlv | ⟨nk, ⟨pk, r, hnpk⟩, hsp⟩
    · exact hlv
    · exfalso
      have hmpk := (Term.hash2_inj hnpk).1
      have hk : Term.val w.nullifyingKey = Term.val nk := (Term.hash3_inj hmpk).2.2
      rw [← hk, ← hC.nullifiers i] at hsp
      exact hfresh _ (List.mem_ofFn.mpr ⟨i, rfl⟩) hsp
  -- a live entry matching a published nullifier is a witness input
  have hmatch : ∀ t e, e ∈ a.ps.live t → SpentBy tn (List.ofFn a.tx.pub.nullifiers) e →
      t = w.token ∧ e ∈ transactSpentPositions tn w := by
    rintro t ⟨⟨etn, epos⟩, epre⟩ he ⟨hetn, nk, ⟨pk, r, hnpk⟩, hnul⟩
    simp only at hetn hnul
    subst hetn
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hnul
    rw [hC.nullifiers i] at hi
    obtain ⟨hk, hpos⟩ := nullifier_inj hi
    subst hpos
    obtain ⟨htok, hpre⟩ := ih2 _ _ _ _ _ _ he (hlive i)
    refine ⟨htok, List.mem_ofFn.mpr ⟨i, ?_⟩⟩
    rw [hpre]
  have hnodup : (transactSpentPositions tn w).Nodup := by
    refine ofFn_nodup_of_ne_any _ fun i j hij heq => hne i j hij ?_
    rw [hC.nullifiers i, hC.nullifiers j]
    simp only [Prod.mk.injEq] at heq
    rw [heq.1.2]
  obtain ⟨rest, hrest⟩ := removeAll_of_subset (ih5 w.token) hnodup (by
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact hlive i)
  have hspentby : ∀ e ∈ transactSpentPositions tn w, SpentBy tn (List.ofFn a.tx.pub.nullifiers) e := by
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact ⟨rfl, w.nullifyingKey, ⟨w.publicKey, w.randomIn i, rfl⟩,
      List.mem_ofFn.mpr ⟨i, (hC.nullifiers i)⟩⟩
  refine ⟨w, hC, ⟨rest, hrest, ?_⟩, ?_⟩
  · rw [removeAll_eq_filter (ih5 w.token) hrest, ← hps']
    apply List.filter_congr
    intro e he
    simp only [decide_eq_decide]
    exact ⟨fun h hw => h (hspentby e hw), fun h hs => h (hmatch _ e he hs).2⟩
  · intro t ht
    rw [← hps']
    apply List.filter_eq_self.mpr
    intro e he
    simp only [decide_eq_true_eq]
    exact fun hs => ht (hmatch t e he hs).1

end ArmadaLean.Cctp
