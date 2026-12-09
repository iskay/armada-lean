-- ABOUTME: The hub pool's invariants hold in every hub state of the honest-key machine's log.
-- ABOUTME: Each pool operation keeps them, then every hub transaction, callback frames of any depth, finalize and reorg.
/-
  ArmadaLean.Cctp.HubInvariant — `hub_log_invariant` and `hub_pool_invariants`.

  Design record: statement batch 1 (`.context/phase3/batch1-statements.md`, helper H1) and the
  policy decision of model sheet v2.1 §15. On the `honest` machine (ceremony keys only, Circle
  linking remote tokens only to USDC) and under sound proofs, every
  hub state the log records (the finalized snapshot and every pending state) satisfies
  `PoolInvariants`, so `cctp_inputs_live` applies to every transaction the hub accepts.

  The pool changes in three ways: a batch of decoded leaves is appended (`insert_preserves`,
  used by `creditLeaves` and `creditBatch`), or an accepted transaction's nullifiers are marked
  (`nullify_preserves`, which needs `nullify_core`: the argument of `cctp_inputs_live`). Every
  other effect leaves the live set, the nullifiers and the trees alone. The lemmas are stated
  premise-free (`PoolPreserves R`, `Preserves R`, the frame as a `KeptFrame`), so the
  type-doctrine lint sees no repeated hypothesis.
-/
import ArmadaLean.Cctp.Invariants
import ArmadaLean.Types.Reachable

namespace ArmadaLean.Cctp

open Classical

/-- `R` keeps the pool invariants. -/
def PoolPreserves (R : PoolState → PoolState → Prop) : Prop :=
  ∀ ps ps', PoolInvariants ps → R ps ps' → PoolInvariants ps'

/-! ### Appending leaves -/

theorem withPositionsFrom_mem_iff {α : Type} (start : Nat) (l : List α) (p : Nat × α) :
    p ∈ withPositionsFrom start l ↔ ∃ k, ∃ hk : k < l.length, p = (start + k, l[k]) := by
  induction l generalizing start with
  | nil => simp [withPositionsFrom]
  | cons a rest ih =>
    simp only [withPositionsFrom, List.mem_cons, ih, List.length_cons]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨k + 1, by omega, by simp [Nat.add_assoc, Nat.add_comm 1 k]⟩
    · rintro ⟨k, hk, rfl⟩
      cases k with
      | zero => left; simp
      | succ k => right; exact ⟨k, by omega, by simp [Nat.add_assoc, Nat.add_comm 1 k]⟩

/-- The entries a decoded batch places: each decoded leaf at its position. -/
def placedOf (tn pos : Nat) (dec : List (Option CommitmentPreimage)) :
    List ((Nat × Nat) × CommitmentPreimage) :=
  (withTreePositionsFrom tn pos dec).filterMap fun e => e.2.map fun pre => (e.1, pre)

theorem placedOf_mem {tn pos : Nat} {dec : List (Option CommitmentPreimage)}
    {e : (Nat × Nat) × CommitmentPreimage} :
    e ∈ placedOf tn pos dec ↔ ∃ k, ∃ hk : k < dec.length, dec[k] = some e.2 ∧ e.1 = (tn, pos + k) := by
  simp only [placedOf, withTreePositionsFrom, List.filterMap_map, List.mem_filterMap,
    Function.comp_def, Option.map_eq_some_iff]
  constructor
  · rintro ⟨q, hq, pre, hpre, rfl⟩
    obtain ⟨k, hk, rfl⟩ := (withPositionsFrom_mem_iff pos dec q).mp hq
    exact ⟨k, hk, hpre, rfl⟩
  · rintro ⟨k, hk, hd, he⟩
    refine ⟨(pos + k, dec[k]), (withPositionsFrom_mem_iff pos dec _).mpr ⟨k, hk, rfl⟩, e.2, hd, ?_⟩
    rw [← he]

theorem Decodes.index {cs : List Term} {dec : List (Option CommitmentPreimage)} (h : Decodes cs dec)
    (k : Nat) (hk : k < cs.length) :
    ∃ hk' : k < dec.length, match dec[k] with
      | some pre => hashCommitment pre = cs[k]
      | none => ∀ pre, hashCommitment pre ≠ cs[k] := by
  obtain ⟨hlen, hall⟩ := h
  have hk' : k < dec.length := hlen ▸ hk
  refine ⟨hk', ?_⟩
  have hmem : (cs[k], dec[k]) ∈ cs.zip dec := by
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp [List.length_zip]; omega, by simp⟩
  exact hall _ hmem

/-- One insertion keeps every root a root of a prefix: the new root is the root of the
    whole new leaf list, and an old prefix stays a prefix of the appended list. -/
theorem insertLeaves_rootsOfPrefixes (trees : List TreeState) (newLeaves : List Term)
    (ih : ∀ tn r, r ∈ rootsAt trees tn → ∃ ls, ls <+: leavesAt trees tn ∧ r = treeRoot TreeDepth ls) :
    ∀ tn r, r ∈ rootsAt (insertLeaves trees newLeaves) tn →
      ∃ ls, ls <+: leavesAt (insertLeaves trees newLeaves) tn ∧ r = treeRoot TreeDepth ls := by
  intro tn r hr
  rw [insertLeaves_rootsAt] at hr
  rw [insertLeaves_leavesAt]
  by_cases h : tn = insertTree trees newLeaves.length
  · rw [if_pos h] at hr
    rw [if_pos h]
    rcases List.mem_cons.mp hr with hr | hr
    · exact ⟨_, List.prefix_refl _, hr⟩
    · obtain ⟨ls, hpre, hls⟩ := ih tn r hr
      exact ⟨ls, hpre.trans (List.prefix_append _ _), hls⟩
  · rw [if_neg h] at hr
    rw [if_neg h]
    exact ih tn r hr


theorem placedOf_nodup (tn pos : Nat) (dec : List (Option CommitmentPreimage)) :
    (placedOf tn pos dec).Nodup := by
  unfold placedOf
  refine List.Pairwise.filterMap _ ?_ (withTreePositionsFrom_nodup tn pos dec)
  intro a a' hne b hb b' hb' hbb
  subst hbb
  apply hne
  simp only [Option.map_eq_some_iff] at hb hb'
  obtain ⟨x, hx, rfl⟩ := hb
  obtain ⟨x', hx', hxx⟩ := hb'
  simp only [Prod.mk.injEq] at hxx
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := a'
  simp only at hx hx' hxx ⊢
  rw [hx, hx', hxx.1, hxx.2]

/-- Appending a decoded batch of leaves keeps the pool invariants: the batch lands past every
    existing position, each decoded leaf becomes live at its position, nothing is spent. -/
theorem insert_preserves (leaves : List Term) (dec : List (Option CommitmentPreimage)) :
    PoolPreserves fun ps ps' => Decodes leaves dec ∧ ps' = { ps with
      live := fun t => (placedOf (insertTree ps.trees leaves.length)
          (insertStart ps.trees leaves.length) dec).filter (fun e => decide (e.2.token = t)) ++ ps.live t,
      trees := insertLeaves ps.trees leaves } := by
  rintro ps _ h ⟨hdec, rfl⟩
  obtain ⟨⟨hroots⟩, ⟨hleaves⟩, ⟨ih1, ih2, ih3, ih4, ih5⟩⟩ := h
  simp only [PoolState.leavesAt', PoolState.rootsAt'] at hroots hleaves ih1 ih3
  set tn := insertTree ps.trees leaves.length with htn
  set pos := insertStart ps.trees leaves.length with hposdef
  have hlen : dec.length = leaves.length := hdec.1
  have hpos : pos = (leavesAt ps.trees tn).length := insertStart_eq _ _
  have hge := insertLeaves_leavesAt_length_ge ps.trees leaves
  have htgt : (leavesAt (insertLeaves ps.trees leaves) tn).length = pos + leaves.length :=
    insertLeaves_target_length ps.trees leaves
  have hnew : ∀ e ∈ placedOf tn pos dec, e.1.1 = tn ∧ pos ≤ e.1.2 ∧
      e.1.2 < (leavesAt (insertLeaves ps.trees leaves) tn).length := by
    intro e he
    obtain ⟨k, hk, -, he1⟩ := placedOf_mem.mp he
    rw [he1, htgt]
    exact ⟨rfl, by simp, by simp; omega⟩
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact insertLeaves_rootsOfPrefixes ps.trees leaves hroots
  · intro k p pre hget
    simp only [PoolState.leavesAt'] at hget
    rw [insertLeaves_leavesAt] at hget
    by_cases hk : k = tn ∧ pos ≤ p
    · obtain ⟨rfl, hp⟩ := hk
      rw [if_pos rfl, List.getElem?_append_right (by omega), ← hpos] at hget
      obtain ⟨hj, hlj⟩ := List.getElem?_eq_some_iff.mp hget
      obtain ⟨hk', hd⟩ := hdec.index (p - pos) hj
      left
      refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, by simp⟩)
      split at hd
      · rename_i pre' hpre'
        have := hashCommitment_inj (hd.trans hlj)
        subst this
        exact placedOf_mem.mpr ⟨p - pos, hk', hpre', by simp; omega⟩
      · exact absurd hlj.symm (hd pre)
    · have hold : (leavesAt ps.trees k)[p]? = some (hashCommitment pre) := by
        by_cases hkt : k = tn
        · rw [if_pos hkt] at hget
          have hp : p < pos := by
            by_contra hc; exact hk ⟨hkt, by omega⟩
          subst hkt
          rwa [List.getElem?_append_left (by omega)] at hget
        · rwa [if_neg hkt] at hget
      rcases hleaves k p pre hold with hl | hs
      · exact Or.inl (List.mem_append_right _ hl)
      · exact Or.inr hs
  · intro t k p pre hmem
    simp only [PoolState.leavesAt']
    rcases List.mem_append.mp hmem with hn | ho
    · obtain ⟨h1, -, h3⟩ := hnew _ (List.mem_filter.mp hn).1
      simp only at h1 h3
      rw [h1]; exact h3
    · exact Nat.lt_of_lt_of_le (ih1 t k p pre ho) (hge k)
  · intro t t' k p pre pre' hm hm'
    rcases List.mem_append.mp hm with hn | ho <;> rcases List.mem_append.mp hm' with hn' | ho'
    · obtain ⟨hpl, ht⟩ := List.mem_filter.mp hn
      obtain ⟨hpl', ht'⟩ := List.mem_filter.mp hn'
      obtain ⟨j, hj, hdj, hej⟩ := placedOf_mem.mp hpl
      obtain ⟨j', hj', hdj', hej'⟩ := placedOf_mem.mp hpl'
      simp only [Prod.mk.injEq] at hej hej'
      have hjj : j = j' := by omega
      subst hjj
      have hpp : pre = pre' := Option.some.inj (hdj.symm.trans hdj')
      subst hpp
      simp only [decide_eq_true_eq] at ht ht'
      exact ⟨ht.symm.trans ht', rfl⟩
    · obtain ⟨h1, h2, -⟩ := hnew _ (List.mem_filter.mp hn).1
      have := ih1 t' k p pre' ho'
      simp only at h1 h2; subst h1; omega
    · obtain ⟨h1, h2, -⟩ := hnew _ (List.mem_filter.mp hn').1
      have := ih1 t k p pre ho
      simp only at h1 h2; subst h1; omega
    · exact ih2 t t' k p pre pre' ho ho'
  · intro k p nk hsp
    simp only [PoolState.leavesAt']
    exact Nat.lt_of_lt_of_le (ih3 k p nk hsp) (hge k)
  · intro t k p pre hmem nk hsp
    rcases List.mem_append.mp hmem with hn | ho
    · obtain ⟨h1, h2, -⟩ := hnew _ (List.mem_filter.mp hn).1
      have := ih3 k p nk hsp
      simp only at h1 h2; subst h1; omega
    · exact ih4 t k p pre ho nk hsp
  · intro t
    refine List.nodup_append.mpr ⟨(placedOf_nodup tn pos dec).filter _, ih5 t, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨h1, h2, -⟩ := hnew _ (List.mem_filter.mp ha).1
    have := ih1 t a.1.1 a.1.2 a.2 hb
    rw [h1] at this; omega


/-- The invariants read only the live set, the nullifiers and the trees. -/
theorem congr_preserves :
    PoolPreserves fun ps ps' => ps'.live = ps.live ∧ ps'.spent = ps.spent ∧ ps'.trees = ps.trees := by
  rintro ⟨live, spent, trees, held, pre, pub, pay, fr, tf⟩
    ⟨live', spent', trees', held', pre', pub', pay', fr', tf'⟩ h ⟨hl, hs, ht⟩
  simp only at hl hs ht
  subst hl hs ht
  exact ⟨⟨h.roots.roots⟩, ⟨h.leaves.leaf⟩, h.liveSpent⟩

/-- `creditLeaves` keeps the invariants. -/
theorem creditLeaves_preserves (leaves : List Term) (dec : List (Option CommitmentPreimage)) :
    PoolPreserves fun ps ps' => Decodes leaves dec ∧ ps' = creditLeaves ps leaves dec := by
  rintro ps _ h ⟨hdec, rfl⟩
  unfold creditLeaves
  split
  · exact h
  · exact congr_preserves _ _ (insert_preserves leaves dec ps _ h ⟨hdec, rfl⟩) ⟨rfl, rfl, rfl⟩

theorem placedOf_map_some (tn pos : Nat) (pres : List CommitmentPreimage) :
    placedOf tn pos (pres.map some) = withTreePositionsFrom tn pos pres := by
  induction pres generalizing pos with
  | nil => rfl
  | cons a rest ih =>
    have := ih (pos + 1)
    simp only [placedOf, withTreePositionsFrom, withPositionsFrom, List.map_cons,
      List.filterMap_cons, Option.map_some] at this ⊢
    rw [this]

theorem decodes_map_some (pres : List CommitmentPreimage) :
    Decodes (pres.map hashCommitment) (pres.map some) := by
  refine ⟨by simp, ?_⟩
  intro x hx
  rw [List.zip_map', List.mem_map] at hx
  obtain ⟨a, -, rfl⟩ := hx
  rfl

/-- `creditBatch` keeps the invariants. -/
theorem creditBatch_preserves (pres : List CommitmentPreimage) :
    PoolPreserves fun ps ps' => ps' = creditBatch ps pres := by
  rintro ps _ h rfl
  have := insert_preserves (pres.map hashCommitment) (pres.map some) ps _ h ⟨decodes_map_some pres, rfl⟩
  refine congr_preserves _ _ this ⟨?_, rfl, rfl⟩
  funext t
  simp only [creditBatch, List.length_map, placedOf_map_some]

/-! ### Nullifying -/

/-- Nullifying an accepted transaction keeps the invariants, under sound proofs and the ceremony
    key of its shape: every newly spent nullifier names an input, which sits inside its tree, and
    the only live entries it could make unspendable are the inputs themselves, which it drops. -/
theorem nullify_preserves (C : SoundCrypto) :
    PoolPreserves fun ps ps' => ∃ (keys : Shape → Option VKey) (caller : Term) (tx : HubTx C.crypto),
      tx.Valid ps keys caller ∧ keys tx.shape = some (.ceremony tx.shape) ∧ nullifyTx ps tx = some ps' := by
  rintro ps _ hInv ⟨keys, caller, tx, hValid, hKey, hNull⟩
  have hMarkMem : ∀ {s s' : NullifierSet} {ns : List Term}, markSpent s ns = some s' →
      ∀ x, x ∈ s' ↔ x ∈ s ∨ x ∈ ns := by
    intro s s' ns h x
    induction ns generalizing s with
    | nil => simp only [markSpent, Option.some.injEq] at h; subst h; simp
    | cons n ns ih =>
      simp only [markSpent] at h
      split at h
      · cases h
      · rw [ih h]; simp only [List.mem_cons]; tauto
  obtain ⟨w, hC, hlive, hmatch, spent', hMark, hps'⟩ :=
    nullify_core C ⟨ps, hInv, keys, caller, tx, hValid, hKey, _, hNull⟩
  simp only at hps'
  rw [hps']
  obtain ⟨⟨hroots⟩, ⟨hleaves⟩, ⟨ih1, ih2, ih3, ih4, ih5⟩⟩ := hInv
  set tn := tx.bp.treeNumber with htn
  set nulls := List.ofFn tx.pub.nullifiers with hnulls
  -- a newly spent nullifier names an input's position, with the witness's key
  have hnew : ∀ nk p, nullifier nk p ∈ nulls → ∃ i, p = w.leavesIndices i ∧ nk = Term.val w.nullifyingKey := by
    intro nk p hn
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hn
    rw [hC.nullifiers i] at hi
    obtain ⟨h1, h2⟩ := nullifier_inj hi
    exact ⟨i, h2.symm, h1.symm⟩
  have hspent : ∀ k x, x ∈ (if k = tn then spent' else ps.spent k) ↔
      x ∈ ps.spent k ∨ (k = tn ∧ x ∈ nulls) := by
    intro k x
    split
    · rename_i hk; subst hk; rw [hMarkMem hMark]; simp
    · rename_i hk; simp [hk]
  refine ⟨⟨hroots⟩, ⟨?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k p pre hget
    rcases hleaves k p pre hget with hl | ⟨nk, hkey, hsp⟩
    · by_cases hs : SpentBy tn nulls ((k, p), pre)
      · obtain ⟨hk, nk, hkey, hn⟩ := hs
        simp only at hk hn
        exact Or.inr ⟨nk, hkey, (hspent k _).mpr (Or.inr ⟨hk, hn⟩)⟩
      · exact Or.inl (List.mem_filter.mpr ⟨hl, by simpa using hs⟩)
    · exact Or.inr ⟨nk, hkey, (hspent k _).mpr (Or.inl hsp)⟩
  · intro t k p pre hm
    exact ih1 t k p pre (List.mem_filter.mp hm).1
  · intro t t' k p pre pre' hm hm'
    exact ih2 t t' k p pre pre' (List.mem_filter.mp hm).1 (List.mem_filter.mp hm').1
  · intro k p nk hsp
    rcases (hspent k _).mp hsp with ho | ⟨hk, hn⟩
    · exact ih3 k p nk ho
    · obtain ⟨i, rfl, -⟩ := hnew nk p hn
      subst hk
      exact ih1 w.token tn _ _ (hlive i)
  · intro t k p pre hm nk hsp
    obtain ⟨hl, hf⟩ := List.mem_filter.mp hm
    rcases (hspent k _).mp hsp with ho | ⟨hk, hn⟩
    · exact ih4 t k p pre hl nk ho
    · obtain ⟨i, rfl, rfl⟩ := hnew nk p hn
      subst hk
      obtain ⟨htok, hpre⟩ := ih2 _ _ _ _ _ _ hl (hlive i)
      subst htok
      apply (by simpa using hf : ¬ SpentBy tn nulls ((tn, w.leavesIndices i), pre))
      refine ⟨rfl, w.nullifyingKey, ?_, ?_⟩
      · rw [hpre]; exact ⟨w.publicKey, w.randomIn i, rfl⟩
      · exact List.mem_ofFn.mpr ⟨i, hC.nullifiers i⟩
  · intro t
    exact (ih5 t).filter _



/-! ### Hub steps -/

/-- The hub-chain invariant of the honest-key machine: the pool's invariants, and every key in the
    registry the ceremony key of its own shape. -/
structure HubInv (s : HubChain) : Prop where
  pool : PoolInvariants s.hub.pool
  keys : s.KeysOK ceremonyOnly

/-- `R` keeps the hub invariant. -/
def Preserves (R : HubChain → HubChain → Prop) : Prop :=
  ∀ s s', HubInv s → R s s' → HubInv s'

/-- A callback frame that keeps the hub invariant. -/
structure KeptFrame where
  F : Frame
  keeps : Preserves F

/-- Validation keeps the invariants, transaction by transaction, under honest keys. -/
theorem validateRun_preserves (C : SoundCrypto) (keys : Shape → Option VKey) (caller : Term) :
    PoolPreserves fun ps ps' => (∀ sh k, keys sh = some k → ceremonyOnly sh k) ∧
      ∃ txs : List (HubTx C.crypto), ValidateRun keys caller ps txs ps' := by
  rintro ps ps' hInv ⟨hKeys, txs, h⟩
  revert hInv
  induction h with
  | nil => exact id
  | cons hValid hNull _ ih =>
    intro hInv
    obtain ⟨-, -, -, -, -, k, hk, -⟩ := id hValid
    have hKey := hKeys _ _ hk
    rw [hKey.1] at hk
    exact ih (nullify_preserves C _ _ hInv ⟨_, _, _, hValid, hk, hNull⟩)

theorem tokenCall_preserves (F : KeptFrame) (t : Term) (op : Ledger → Option Ledger) :
    Preserves fun s s' => s.TokenCall F.F t op s' := by
  rintro s s' hI (⟨-, L', -, rfl⟩ | ⟨-, s₁, L₂, h1, -, h2⟩)
  · exact ⟨hI.pool, hI.keys⟩
  · have i1 := F.keeps _ _ hI h1
    exact F.keeps _ _ (by exact ⟨i1.pool, i1.keys⟩) h2

theorem recordFee_preserves (F : KeptFrame) (priv : Bool) (fees : List (Term × FeeLeg)) :
    Preserves fun s s' => s.RecordFee F.F priv fees s' := by
  rintro s s' hI (⟨m, -, -, hf⟩ | ⟨-, rfl⟩)
  · exact F.keeps _ _ (by exact ⟨hI.pool, hI.keys⟩) hf
  · exact hI

theorem shieldIn_preserves (F : KeptFrame) (caller : Term) (integ : Option Term) (r : ShieldRequest)
    (leg : FeeLeg) : Preserves fun s s' => s.ShieldIn F.F caller integ r leg s' := by
  rintro s s' hI ⟨-, -, -, priv, -, -, s₁, h1, -, s₂, h2, s₃, h3, h4⟩
  have i1 := tokenCall_preserves F _ _ _ _ hI h1
  have i2 : HubInv s₂ := by
    rcases h2 with ⟨-, rfl⟩ | ⟨-, h2⟩
    · exact i1
    · exact tokenCall_preserves F _ _ _ _ i1 h2
  have i3 : HubInv s₃ := by
    rcases h3 with ⟨-, rfl⟩ | ⟨i, -, -, h3⟩
    · exact i2
    · exact tokenCall_preserves F _ _ _ _ i2 h3
  exact recordFee_preserves F _ _ _ _ i3 h4

theorem shieldRun_preserves (F : KeptFrame) (caller : Term) (integ : Option Term) :
    Preserves fun s s' => ∃ xs, ShieldRun F.F caller integ s xs s' := by
  rintro s s' hI ⟨xs, h⟩
  revert hI
  induction h with
  | nil => exact id
  | cons hIn _ ih => exact fun hI => ih (shieldIn_preserves F _ _ _ _ _ _ hI hIn)

theorem inboundRun_preserves (F : KeptFrame) (caller : Term) :
    Preserves fun s s' => ∃ xs, InboundRun F.F caller s xs s' := by
  rintro s s' hI ⟨xs, h⟩
  revert hI
  induction h with
  | nil => exact id
  | cons hFee _ ih =>
    intro hI
    obtain ⟨priv, -, -, L', -, hrec⟩ := hFee
    exact ih (recordFee_preserves F _ _ _ _ (by exact ⟨hI.pool, hI.keys⟩) hrec)

theorem localShieldBatch_preserves (F : KeptFrame) (caller : Term) (integ : Option Term)
    (reqs : List ShieldRequest) (legs : List FeeLeg) :
    Preserves fun s s' => s.LocalShieldBatch F.F caller integ reqs legs s' := by
  rintro s _ hI ⟨-, -, -, -, s₁, hrun, rfl⟩
  have i1 := shieldRun_preserves F _ _ _ _ (by exact ⟨hI.pool, hI.keys⟩) ⟨_, hrun⟩
  exact ⟨creditBatch_preserves _ _ _ i1.pool rfl, i1.keys⟩

theorem handleShield_preserves (F : KeptFrame) (caller : Term) (fin : Bool) (ex : Nat) (src : Domain)
    (body : BurnBody) (fee : Nat) (legs : List FeeLeg) :
    Preserves fun s s' => s.HandleShield F.F caller fin ex src body fee legs s' := by
  rintro s _ hI ⟨-, -, notes, -, -, -, -, -, -, -, -, -, -, -, s₁, hrun, rfl⟩
  have i1 := inboundRun_preserves F _ _ _ hI ⟨_, hrun⟩
  exact ⟨creditBatch_preserves _ _ _ i1.pool rfl, i1.keys⟩

theorem payOut_preserves {C : Crypto} (F : KeptFrame) (tx : HubTx C) :
    Preserves fun s s' => s.PayOut F.F tx s' := by
  rintro s _ hI ⟨-, s₁, h1, rfl⟩
  have i1 := tokenCall_preserves F _ _ _ _ hI h1
  exact ⟨congr_preserves _ _ i1.pool ⟨rfl, rfl, rfl⟩, i1.keys⟩

theorem payRun_preserves {C : Crypto} (F : KeptFrame) :
    Preserves fun s s' => ∃ txs : List (HubTx C), PayRun F.F s txs s' := by
  rintro s s' hI ⟨txs, h⟩
  revert hI
  induction h with
  | nil => exact id
  | skip _ _ ih => exact ih
  | pay _ hPay _ ih => exact fun hI => ih (payOut_preserves F _ _ _ hI hPay)

theorem localTransactBatch_preserves (C : SoundCrypto) (F : KeptFrame) (caller : Term)
    (txs : List (HubTx C.crypto)) (dec : List (Option CommitmentPreimage)) :
    Preserves fun s s' => s.LocalTransactBatch F.F caller txs dec s' := by
  rintro s _ hI ⟨-, -, -, ps₁, hval, s₂, hpay, hdec, rfl⟩
  have p1 := validateRun_preserves C _ _ _ _ hI.pool ⟨hI.keys, _, hval⟩
  have i2 := payRun_preserves (C := C.crypto) F _ _ (by exact ⟨p1, hI.keys⟩) ⟨_, hpay⟩
  exact ⟨creditLeaves_preserves _ _ _ _ i2.pool ⟨hdec, rfl⟩, i2.keys⟩

theorem atomicUnshield_preserves (C : SoundCrypto) (caller o : Term) (tx : HubTx C.crypto) (d : Domain)
    (r : Term) (m : Nat) (n : Term) (rec : BurnRecord) (dec : List (Option CommitmentPreimage)) :
    Preserves fun s s' => s.AtomicUnshield caller o tx d r m n rec dec s' := by
  rintro s _ hI ⟨-, -, -, -, -, -, -, -, -, -, -, hV, -, ps₁, hNull, -, L₁, -, -, -, -, -, -, L₂, -, hdec, rfl⟩
  obtain ⟨-, -, -, -, -, k, hk, -⟩ := id hV
  have hKey := hI.keys _ _ hk
  rw [hKey.1] at hk
  have p1 := nullify_preserves C _ _ hI.pool ⟨_, _, _, hV, hk, hNull⟩
  exact ⟨congr_preserves _ _ (creditLeaves_preserves _ _ _ _ p1 ⟨hdec, rfl⟩) ⟨rfl, rfl, rfl⟩, hI.keys⟩

theorem relay_preserves (F : KeptFrame) (iris : Iris) (now : Nat) (rt : Term) (att : Attestation)
    (legs : List FeeLeg) : Preserves fun s s' => s.Relay F.F iris now rt att legs s' := by
  rintro s s' hI ⟨r, -, -, -, -, cc', L₁, -, body, -, h⟩
  have i1 : HubInv { s with circle := cc', ledger := L₁ } := ⟨hI.pool, hI.keys⟩
  split at h
  · exact handleShield_preserves F _ _ _ _ _ _ _ _ _ i1 h
  · subst h; exact i1

theorem directReceive_preserves (F : KeptFrame) (iris : Iris) (now : Nat) (caller : Term)
    (att : Attestation) (legs : List FeeLeg) :
    Preserves fun s s' => s.DirectReceive F.F iris now caller att legs s' := by
  rintro s s' hI ⟨cc', L₁, -, h⟩
  have i1 : HubInv { s with circle := cc', ledger := L₁ } := ⟨hI.pool, hI.keys⟩
  dsimp only at h
  cases hmsg : att.msg with
  | burn b => rw [hmsg] at h; subst h; exact i1
  | generic g =>
    rw [hmsg] at h
    obtain ⟨-, h⟩ := h
    split at h
    · obtain ⟨body, -, h⟩ := h
      exact handleShield_preserves F _ _ _ _ _ _ _ _ _ i1 h
    · subst h; exact i1

theorem aaveCall_preserves (F : KeptFrame) (op : Ledger → AaveState → Option (Ledger × AaveState)) :
    Preserves fun s s' => s.AaveCall F.F op s' := by
  rintro s s' hI ⟨s₁, L₂, a₂, h1, -, h2⟩
  have i1 := F.keeps _ _ hI h1
  exact F.keeps _ _ (by exact ⟨i1.pool, i1.keys⟩) h2

theorem vaultDeposit_preserves (F : KeptFrame) (c r : Term) (a sh : Nat) :
    Preserves fun s s' => s.VaultDeposit F.F c r a sh s' := by
  rintro s _ hI ⟨-, -, -, minted, -, -, -, -, s₂, h2, s₃, h3, s₄, h4, rfl⟩
  have i1 := tokenCall_preserves F _ _ _ _ (by exact ⟨hI.pool, hI.keys⟩) h2
  have i2 := tokenCall_preserves F _ _ _ _ i1 h3
  have i3 := aaveCall_preserves F _ _ _ i2 h4
  exact ⟨i3.pool, i3.keys⟩

theorem settleFee_preserves (F : KeptFrame) (now : Nat) :
    Preserves fun s s' => s.SettleFee F.F now s' := by
  rintro s s' hI ⟨v₁, -, -, h⟩
  dsimp only at h
  split at h
  · subst h; exact ⟨hI.pool, hI.keys⟩
  · obtain ⟨s₂, h2, s₃, h3, s₅, h5, rfl⟩ := h
    have i2 := aaveCall_preserves F _ _ _ (by exact ⟨hI.pool, hI.keys⟩) h2
    have i3 := tokenCall_preserves F _ _ _ _ i2 h3
    have i5 : HubInv s₅ := by
      rcases h5 with ⟨-, rfl⟩ | ⟨m, -, -, -, h5⟩
      · exact ⟨i3.pool, i3.keys⟩
      · exact F.keeps _ _ (by exact ⟨i3.pool, i3.keys⟩) h5
    exact ⟨i5.pool, i5.keys⟩

theorem vaultRedeem_preserves (F : KeptFrame) (now : Nat) (c r o : Term) (sh a : Nat) :
    Preserves fun s s' => s.VaultRedeem F.F now c r o sh a s' := by
  rintro s _ hI ⟨-, -, -, L₀, -, s₁, h1, -, L₂, -, s₃, h3, s₄, h4, rfl⟩
  have i1 := settleFee_preserves F _ _ _ (by exact ⟨hI.pool, hI.keys⟩) h1
  have i3 := aaveCall_preserves F _ _ _ (by exact ⟨i1.pool, i1.keys⟩) h3
  have i4 := tokenCall_preserves F _ _ _ _ i3 h4
  exact ⟨i4.pool, i4.keys⟩

theorem harvest_preserves (F : KeptFrame) (now : Nat) :
    Preserves fun s s' => s.Harvest F.F now s' := by
  rintro s _ hI ⟨-, i, -, -, s₁, h1, rfl⟩
  have i1 := settleFee_preserves F _ _ _ (by exact ⟨hI.pool, hI.keys⟩) h1
  exact ⟨i1.pool, i1.keys⟩

theorem vaultOwnerStep_preserves (c : Term) (op : VaultOwnerOp) :
    Preserves fun s s' => s.VaultOwnerStep c op s' := by
  rintro s s' hI ⟨-, h⟩
  cases op with
  | setYieldFeeBps b => obtain ⟨-, -, -, v₁, -, rfl⟩ := h; exact ⟨hI.pool, hI.keys⟩
  | setFeeModule a => obtain ⟨v₁, -, rfl⟩ := h; exact ⟨hI.pool, hI.keys⟩
  | transferOwnership n => obtain ⟨-, rfl⟩ := h; exact ⟨hI.pool, hI.keys⟩

theorem adapterOwnerStep_preserves (c : Term) (op : AdapterOwnerOp) :
    Preserves fun s s' => s.AdapterOwnerStep c op s' := by
  rintro s s' hI ⟨-, h⟩
  cases op with
  | setPrivacyPool a => subst h; exact ⟨hI.pool, hI.keys⟩
  | transferOwnership n => obtain ⟨-, rfl⟩ := h; exact ⟨hI.pool, hI.keys⟩
  | rescueTokens t d amt => obtain ⟨L', -, rfl⟩ := h; exact ⟨hI.pool, hI.keys⟩

theorem lendAndShield_preserves (C : SoundCrypto) (F : KeptFrame) (tx : HubTx C.crypto) (npk ct : Term)
    (dec : List (Option CommitmentPreimage)) (legs : List FeeLeg) :
    Preserves fun s s' => s.LendAndShield F.F tx npk ct dec legs s' := by
  rintro s _ hI ⟨-, -, -, -, -, -, -, -, s₁, h1, -, -, s₂, shares, h2, L₃, -, s₄, h4, rfl⟩
  have i1 := localTransactBatch_preserves C F _ _ _ _ _ (by exact ⟨hI.pool, hI.keys⟩) h1
  have i2 := vaultDeposit_preserves F _ _ _ _ _ _ i1 h2
  have i4 := localShieldBatch_preserves F _ _ _ _ _ _ (by exact ⟨i2.pool, i2.keys⟩) h4
  exact ⟨i4.pool, i4.keys⟩

theorem redeemAndShield_preserves (C : SoundCrypto) (F : KeptFrame) (now : Nat) (tx : HubTx C.crypto)
    (npk ct fnpk fct : Term) (fee : Nat) (dec : List (Option CommitmentPreimage)) (legs : List FeeLeg) :
    Preserves fun s s' => s.RedeemAndShield F.F now tx npk ct fnpk fct fee dec legs s' := by
  rintro s _ hI ⟨-, -, -, -, -, -, -, -, s₁, h1, -, -, L₂, -, s₂, assets, h2, -, -, L₃, -, s₄, h4, rfl⟩
  have i1 := localTransactBatch_preserves C F _ _ _ _ _ (by exact ⟨hI.pool, hI.keys⟩) h1
  have i2 := vaultRedeem_preserves F _ _ _ _ _ _ _ _ (by exact ⟨i1.pool, i1.keys⟩) h2
  have i4 := localShieldBatch_preserves F _ _ _ _ _ _ (by exact ⟨i2.pool, i2.keys⟩) h4
  exact ⟨i4.pool, i4.keys⟩

theorem gaslessShield_preserves (F : KeptFrame) (now : Nat) (i : HubIntent) (legs : List FeeLeg) :
    Preserves fun s s' => s.GaslessShield F.F now i legs s' := by
  rintro s s' hI ⟨-, -, -, -, -, s₂, h2, s₃, h3, h⟩
  have i2 := tokenCall_preserves F _ _ _ _ (by exact ⟨hI.pool, hI.keys⟩) h2
  have i3 := tokenCall_preserves F _ _ _ _ i2 h3
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact localShieldBatch_preserves F _ _ _ _ _ _ i3 h
  · exact F.keeps _ _ i3 h

theorem ownerStep_preserves (c : Term) (op : HubOwnerOp) :
    Preserves fun s s' => op.KeyOK honest.keys ∧ s.OwnerStep c op s' := by
  rintro s _ hI ⟨hk, -, -, rfl⟩
  cases op with
  | setVerificationKey sh k =>
    refine ⟨hI.pool, ?_⟩
    intro sh' k' hk'
    simp only [HubOwnerOp.apply] at hk'
    split at hk'
    · rename_i hsh; subst hsh; cases hk'; exact hk
    · exact hI.keys sh' k' hk'
  | setShieldFee r => exact ⟨congr_preserves _ _ hI.pool ⟨rfl, rfl, rfl⟩, hI.keys⟩
  | _ => exact ⟨hI.pool, hI.keys⟩

/-- One hub transaction keeps the invariant, given a frame that does. -/
theorem exec_preserves (C : SoundCrypto) (F : KeptFrame) (ctx : Ctx) :
    Preserves fun s s' => ∃ tx : HubTxn C.crypto, s.Exec honest F.F ctx tx s' := by
  rintro s s' hI ⟨tx, h⟩
  cases tx with
  | localShield => exact localShieldBatch_preserves F _ _ _ _ _ _ hI h.2
  | localTransact => exact localTransactBatch_preserves C F _ _ _ _ _ hI h.2
  | atomicUnshield => exact atomicUnshield_preserves C _ _ _ _ _ _ _ _ _ _ _ hI h.2.2
  | relay => exact relay_preserves F _ _ _ _ _ _ _ hI h
  | directReceive => exact directReceive_preserves F _ _ _ _ _ _ _ hI h.2
  | handlerCall => exact handleShield_preserves F _ _ _ _ _ _ _ _ _ hI h.2.2
  | lendAndShield => exact lendAndShield_preserves C F _ _ _ _ _ _ _ hI h
  | redeemAndShield => exact redeemAndShield_preserves C F _ _ _ _ _ _ _ _ _ _ _ hI h
  | vaultDeposit => exact vaultDeposit_preserves F _ _ _ _ _ _ hI h.2
  | vaultRedeem => exact vaultRedeem_preserves F _ _ _ _ _ _ _ _ hI h.2
  | harvest => exact harvest_preserves F _ _ _ hI h
  | vaultOwner => exact vaultOwnerStep_preserves _ _ _ _ hI h
  | adapterOwner => exact adapterOwnerStep_preserves _ _ _ _ hI h
  | owner => exact ownerStep_preserves _ _ _ _ hI ⟨h.1, h.2.2⟩
  | acceptOwnership => obtain ⟨-, rfl⟩ := h; exact ⟨hI.pool, hI.keys⟩
  | gov => subst h; exact ⟨hI.pool, hI.keys⟩
  | govWindDown => obtain ⟨-, rfl⟩ := h; exact ⟨hI.pool, hI.keys⟩
  | syncRevenue => subst h; exact ⟨hI.pool, hI.keys⟩
  | triggerWindDown => obtain ⟨-, -, -, rfl⟩ := h; exact ⟨hI.pool, hI.keys⟩
  | signIntent => obtain ⟨-, -, rfl⟩ := h; exact ⟨hI.pool, hI.keys⟩
  | signPermit => obtain ⟨-, -, rfl⟩ := h; exact ⟨hI.pool, hI.keys⟩
  | submitPermit => obtain ⟨-, -, -, L', -, rfl⟩ := h; exact ⟨hI.pool, hI.keys⟩
  | gaslessShield => exact gaslessShield_preserves F _ _ _ _ _ hI h
  | transfer => obtain ⟨-, L', -, rfl⟩ := h; exact ⟨hI.pool, hI.keys⟩
  | transferFrom => obtain ⟨-, L', -, rfl⟩ := h; exact ⟨hI.pool, hI.keys⟩
  | approve => obtain ⟨-, L', -, rfl⟩ := h; exact ⟨hI.pool, hI.keys⟩
  | foreignBurn => obtain ⟨-, -, L', -, rfl⟩ := h; exact ⟨hI.pool, hI.keys⟩
  | sendGeneric => obtain ⟨-, -, rfl⟩ := h; exact ⟨hI.pool, hI.keys⟩
  | circle => obtain ⟨-, rfl⟩ := h; exact ⟨hI.pool, hI.keys⟩
  | ledger => obtain ⟨-, rfl⟩ := h; exact ⟨hI.pool, hI.keys⟩
  | aave => subst h; exact ⟨hI.pool, hI.keys⟩

/-- Callback frames of every depth keep the invariant. -/
theorem hubFrame_keeps (C : SoundCrypto) (ctx : Ctx) :
    ∀ n, Preserves (hubFrame (C := C.crypto) honest ctx n)
  | 0 => fun s s' hI h => by
      have h' : s' = s := h
      subst h'; exact hI
  | n + 1 => fun s s' hI h => by
      induction h with
      | refl => exact hI
      | tail _ hstep ih =>
        obtain ⟨tx, hx⟩ := hstep
        exact exec_preserves C ⟨_, hubFrame_keeps C ctx n⟩ ctx _ _ ih ⟨tx, hx⟩

/-- A hub transaction of the honest-key machine keeps the invariant. -/
theorem hubStep_preserves (C : SoundCrypto) (ctx : Ctx) :
    Preserves fun s s' => ∃ tx : HubTxn C.crypto, HubChain.Step honest ctx s tx s' := by
  rintro s s' hI ⟨tx, n, hx⟩
  exact exec_preserves C ⟨_, hubFrame_keeps C ctx n⟩ ctx _ _ hI ⟨tx, hx⟩

/-! ### The log -/

/-- A freshly deployed pool satisfies the invariants: one empty tree, nothing live, nothing
    spent. -/
theorem genesis_poolInvariants (r : FeeRatio) : PoolInvariants (genesis r) := by
  have hleaves : ∀ tn, leavesAt genesisTrees tn = [] := by
    intro tn
    cases tn <;> rfl
  refine ⟨⟨fun tn root hr => ?_⟩, ⟨fun tn pos pre h => ?_⟩, genesis_live_spent_invariant r⟩
  · cases tn with
    | zero =>
      simp only [genesis, PoolState.rootsAt', rootsAt, genesisTrees, List.getElem?_cons_zero,
        List.mem_singleton] at hr
      exact ⟨[], List.nil_prefix, hr⟩
    | succ n =>
      simp only [genesis, PoolState.rootsAt', rootsAt, genesisTrees, List.getElem?_cons_succ,
        List.getElem?_nil, List.not_mem_nil] at hr
  · simp only [genesis, PoolState.leavesAt', hleaves, List.getElem?_nil] at h
    cases h

/-- Every hub state the honest-key machine's log records keeps the hub invariant: the finalized
    snapshot and every pending state, under sound proofs. Reorgs re-execute from the snapshot,
    so this, not only the current state, is what the induction needs. -/
theorem hub_log_invariant (C : SoundCrypto) (σ : ReachableState (system C.crypto honest)) :
    HubInv σ.state.hub.snapshot ∧ ∀ x ∈ σ.state.hub.pending, HubInv x.2 := by
  obtain ⟨σ, hr⟩ := σ
  have htrace : ∀ (ctx : Ctx) {s : HubChain} {l : List (HubTxn C.crypto × HubChain)},
      Trace (HubChain.Step honest ctx) s l → HubInv s → ∀ x ∈ l, HubInv x.2 := by
    intro ctx s l h
    induction h with
    | nil => intro _ x hx; cases hx
    | cons hTx _ ih =>
      intro hI x hx
      rcases hTx with h | h
      · have h1 := hubStep_preserves C ctx _ _ hI ⟨_, h⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h1
        · exact ih h1 x hx
      · subst h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hI
        · exact ih hI x hx
  refine Machine.invariant (system C.crypto honest)
    (P := fun σ => HubInv σ.hub.snapshot ∧ ∀ x ∈ σ.hub.pending, HubInv x.2) ?_ ?_ σ hr
  · rintro σ ⟨hpend, hfresh, hkeys, -, -, -, -⟩
    refine ⟨⟨?_, hkeys⟩, by rw [hpend]; simp⟩
    rw [hfresh.1]
    exact genesis_poolInvariants _
  · rintro σ σ' ⟨hs, hp⟩ hstep
    have hcur : HubInv σ.hub.current := by
      unfold Chain.current
      cases hl : σ.hub.pending.getLast? with
      | none => simpa using hs
      | some x => simpa using hp x (List.mem_of_getLast? hl)
    cases hstep with
    | hubTx tx s' hAtt =>
      refine ⟨hs, ?_⟩
      intro x hx
      simp only [Chain.submit, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hp x hx
      · rcases hAtt with h | h
        · exact hubStep_preserves C _ _ _ hcur ⟨tx, h⟩
        · rw [h]; exact hcur
    | hubFinalize k =>
      refine ⟨?_, fun x hx => hp x (List.mem_of_mem_drop hx)⟩
      show HubInv (((σ.hub.pending.take k).getLast?.map Prod.snd).getD σ.hub.snapshot)
      cases hl : (σ.hub.pending.take k).getLast? with
      | none => simpa using hs
      | some x => simpa using hp x (List.mem_of_mem_take (List.mem_of_getLast? hl))
    | hubReorg h' hReorg =>
      obtain ⟨hsnap, -, htr⟩ := hReorg
      refine ⟨hsnap ▸ hs, ?_⟩
      exact htrace _ htr (hsnap ▸ hs)
    | clientTx => exact ⟨hs, hp⟩
    | clientFinalize => exact ⟨hs, hp⟩
    | clientReorg => exact ⟨hs, hp⟩
    | attestBurn => exact ⟨hs, hp⟩
    | attestGeneric => exact ⟨hs, hp⟩
    | reattest => exact ⟨hs, hp⟩
    | rotate => exact ⟨hs, hp⟩
    | tick => exact ⟨hs, hp⟩

/-- In every reachable state of the honest-key machine, the hub pool satisfies the pool
    invariants, under sound proofs; so `cctp_inputs_live` applies to every transaction the hub
    accepts. -/
theorem hub_pool_invariants (C : SoundCrypto) (σ : ReachableState (system C.crypto honest)) :
    PoolInvariants σ.state.hub.current.hub.pool := by
  obtain ⟨hs, hp⟩ := hub_log_invariant C σ
  unfold Chain.current
  cases hl : σ.state.hub.pending.getLast? with
  | none => simpa using hs.pool
  | some x => simpa using (hp x (List.mem_of_getLast? hl)).pool

end ArmadaLean.Cctp
