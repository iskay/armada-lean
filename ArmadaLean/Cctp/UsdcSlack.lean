-- ABOUTME: The proof machinery of usdc_solvent: the hub pool's USDC slack (balance minus live USDC notes) never falls.
-- ABOUTME: Every hub transaction, callback frames of any depth, finalize and reorg keep it, so it stays non-negative.
/-
  ArmadaLean.Cctp.UsdcSlack — why the hub pool stays solvent in USDC.

  Design record: statement batch 2 (`.context/phase3/batch2-statements.md`) and model sheet
  v2.1 §15 (the honest policy: ceremony keys of deployed shapes, honest Circle links, the wired
  hub). The pool's slack is its USDC balance less the value of its live USDC notes. Every step of
  the honest machine keeps the solvency invariant `SInv` (the hub invariant, the wiring, Circle's
  honest links, no signed intent or permit in the pool's name) and never lowers the slack
  (`SPres`): an inbound shield credits what Circle minted less the fees paid from it; a local
  shield pulls before it credits; a transact removes exactly the notes it spends and adds back
  their value less its payout (`tx_account`, the circuit's balance under the deployed-shape
  bound); an atomic unshield burns exactly what it removes; every other outflow has a source that
  is not the pool (`LedgerSafe`). The slack threads through callback frames because frames keep
  it for every `k`. The lemmas are premise-free or local, so the type-doctrine lint sees no
  repeated hypothesis.
-/
import ArmadaLean.Cctp.HubInvariant

namespace ArmadaLean.Cctp

/-- The value of the hub pool's live USDC notes. -/
def HubChain.usdcNotes (s : HubChain) : Nat :=
  ((s.hub.pool.live ⟨s.hub.usdc⟩).map (·.2.value)).sum

theorem setBalance_balance (L : Ledger) (t h : Term) (v : Nat) (u h' : Term) :
    (L.setBalance t h v).balance u h' = if u = t ∧ h' = h then v else L.balance u h' := rfl

theorem setBalance_allowance (L : Ledger) (t h : Term) (v : Nat) :
    (L.setBalance t h v).allowance = L.allowance := rfl

theorem setAllowance_allowance (L : Ledger) (t o sp : Term) (v : Nat) (u o' sp' : Term) :
    (L.setAllowance t o sp v).allowance u o' sp' =
      if u = t ∧ o' = o ∧ sp' = sp then v else L.allowance u o' sp' := rfl

/-- `op` never lowers holder `h`'s balance of token `u` by more than `amt`, and keeps holder
    `h`'s allowances in `u` at zero. -/
def LedgerSafe (u h : Term) (amt : Nat) (op : Ledger → Option Ledger) : Prop :=
  ∀ L L', op L = some L' → L.balance u h ≤ L'.balance u h + amt ∧
    ((∀ sp, L.allowance u h sp = 0) → ∀ sp, L'.allowance u h sp = 0)

theorem transfer_safe (u h t src dst : Term) (amt : Nat) :
    LedgerSafe u h (if t = u ∧ src = h then amt else 0) (fun L => L.transfer t src dst amt) := by
  intro L L' hL
  simp only [Ledger.transfer] at hL
  split at hL
  · cases hL
    refine ⟨?_, fun h0 sp => by simp only [Ledger.transferEffect, setBalance_allowance]; exact h0 sp⟩
    simp only [Ledger.transferEffect, setBalance_balance]
    by_cases htu : t = u
    · subst htu
      by_cases hs : src = h
      · subst hs
        by_cases hd : dst = src
        · subst hd; simp; omega
        · simp [Ne.symm hd]; omega
      · by_cases hd : dst = h
        · subst hd; simp [hs, Ne.symm hs]
        · simp [hs, Ne.symm hs, Ne.symm hd]
    · simp [htu, Ne.symm htu]
  · cases hL

theorem transferFrom_safe (u h t sp src dst : Term) (amt : Nat) :
    LedgerSafe u h (if t = u ∧ src = h then amt else 0) (fun L => L.transferFrom t sp src dst amt) := by
  intro L L' hL
  simp only [Ledger.transferFrom] at hL
  split at hL
  · rename_i hok
    cases hL
    refine ⟨?_, fun h0 sp' => ?_⟩
    · simp only [Ledger.transferEffect, setBalance_balance]
      have hb : ∀ v, (L.setAllowance t src sp v).balance = L.balance := fun _ => rfl
      simp only [hb]
      by_cases htu : t = u
      · subst htu
        by_cases hs : src = h
        · subst hs
          by_cases hd : dst = src
          · subst hd; simp; omega
          · simp [Ne.symm hd]; omega
        · by_cases hd : dst = h
          · subst hd; simp [hs, Ne.symm hs]
          · simp [hs, Ne.symm hs, Ne.symm hd]
      · simp [htu, Ne.symm htu]
    · simp only [Ledger.transferEffect, setBalance_allowance, setAllowance_allowance]
      split_ifs with hc
      · obtain ⟨rfl, rfl, rfl⟩ := hc
        have := hok.2.2
        rw [h0] at this ⊢
        omega
      · exact h0 sp'
  · cases hL

theorem approve_safe (u h t o sp : Term) (amt : Nat) (ho : t ≠ u ∨ o ≠ h) :
    LedgerSafe u h 0 (fun L => L.approve t o sp amt) := by
  intro L L' hL
  simp only [Ledger.approve] at hL
  split at hL
  · cases hL
    refine ⟨by simp [Ledger.setAllowance], fun h0 sp' => ?_⟩
    simp only [setAllowance_allowance]
    split_ifs with hc
    · obtain ⟨rfl, rfl, -⟩ := hc; simp at ho
    · exact h0 sp'
  · cases hL

theorem approve_balance {t o sp : Term} {amt : Nat} {L L' : Ledger}
    (h : L.approve t o sp amt = some L') : L'.balance = L.balance := by
  simp only [Ledger.approve] at h
  split at h
  · cases h; rfl
  · cases h

theorem mint_safe (u h t m dst : Term) (amt : Nat) :
    LedgerSafe u h 0 (fun L => L.mint t m dst amt) := by
  intro L L' hL
  simp only [Ledger.mint] at hL
  split at hL
  · cases hL
    refine ⟨?_, fun h0 sp => by simp only [setBalance_allowance]; exact h0 sp⟩
    simp only [setBalance_balance]
    split_ifs <;> simp_all
  · cases hL

theorem burn_safe (u h t b : Term) (amt : Nat) :
    LedgerSafe u h (if t = u ∧ b = h then amt else 0) (fun L => L.burn t b amt) := by
  intro L L' hL
  simp only [Ledger.burn] at hL
  split at hL
  · cases hL
    refine ⟨?_, fun h0 sp => by simp only [setBalance_allowance]; exact h0 sp⟩
    simp only [setBalance_balance]
    by_cases hc : u = t ∧ h = b
    · obtain ⟨rfl, rfl⟩ := hc; simp; omega
    · rw [if_neg hc]; split_ifs <;> omega
  · cases hL

/-! ### The solvency invariant -/

/-- The invariant `usdc_solvent`'s proof carries: the hub invariant, the wiring, Circle's honest
    links, and no signed gasless intent or permit in the pool's name. -/
structure SInv (s : HubChain) : Prop where
  hub : HubInv s
  wired : s.Wired
  links : s.circle.LinksOK honest s.hub.usdc
  intents : ∀ i ∈ s.gasless.signedIntents, i.user ≠ s.hub.self
  permits : ∀ pm ∈ s.gasless.signedPermits, pm.owner ≠ s.hub.self

/-- The pool's USDC balance exceeds its live USDC notes by at least `k`. -/
def Slack (k : Nat) (s : HubChain) : Prop :=
  s.usdcNotes + k ≤ s.ledger.balance s.hub.usdc s.hub.self

/-- `R` keeps the solvency invariant, the hub's USDC and address, and never lowers the slack. -/
def SPres (R : HubChain → HubChain → Prop) : Prop :=
  ∀ s s', SInv s → R s s' → SInv s' ∧ s'.hub.usdc = s.hub.usdc ∧ s'.hub.self = s.hub.self ∧
    ∀ k, Slack k s → Slack k s'

/-- `R`, under precondition `pre`, keeps the solvency invariant and the hub's USDC and address, and
    turns slack `k + dIn s` into slack `k + dOut s`. -/
def SStep (pre : HubChain → Prop) (dIn dOut : HubChain → Nat) (R : HubChain → HubChain → Prop) : Prop :=
  ∀ s s', SInv s → pre s → R s s' → SInv s' ∧ s'.hub.usdc = s.hub.usdc ∧ s'.hub.self = s.hub.self ∧
    ∀ k, Slack (k + dIn s) s → Slack (k + dOut s) s'

/-- A callback frame that keeps both the hub invariant and the solvency invariant. -/
structure SFrame where
  F : Frame
  keeps : Preserves F
  skeeps : SPres F

/-- The frame as a `KeptFrame`, for the hub-invariant lemmas. -/
def SFrame.kept (F : SFrame) : KeptFrame := ⟨F.F, F.keeps⟩

/-- A change of the ledger alone to `L'` that lowers the pool's USDC balance by at most `amt` and
    keeps its zero allowances. -/
def LedgerOK (s : HubChain) (amt : Nat) (L' : Ledger) : Prop :=
  s.ledger.balance s.hub.usdc s.hub.self ≤ L'.balance s.hub.usdc s.hub.self + amt ∧
    ((∀ sp, s.ledger.allowance s.hub.usdc s.hub.self sp = 0) →
      ∀ sp, L'.allowance s.hub.usdc s.hub.self sp = 0)

/-- Such a change keeps the invariant and turns slack `k + amt` into slack `k`. -/
theorem ledger_slack (amt : Nat) :
    SStep (fun _ => True) (fun _ => amt) (fun _ => 0)
      (fun s s' => ∃ L', LedgerOK s amt L' ∧ s' = { s with ledger := L' }) := by
  rintro s _ hI - ⟨L', ⟨hb, ha⟩, rfl⟩
  obtain ⟨hh, ⟨w1, w2, w3, w4, w5, w6⟩, hl, hi, hp⟩ := hI
  refine ⟨⟨⟨hh.pool, hh.keys⟩, ⟨w1, w2, w3, w4, ha w5, w6⟩, hl, hi, hp⟩, rfl, rfl, fun k hk => ?_⟩
  unfold Slack at hk ⊢
  simp only [HubChain.usdcNotes] at hk ⊢
  omega

/-- A token call whose operation lowers the pool's USDC balance by at most `amt`, and by nothing
    when the token is not the hub's USDC, keeps the invariant and the immutables and turns slack
    `k + amt` into slack `k`. -/
theorem tokenCall_slack (F : SFrame) (t : Term) (op : Ledger → Option Ledger) (amt : Nat) :
    SStep (fun s => LedgerSafe s.hub.usdc s.hub.self amt op ∧
        ∀ s₁ : HubChain, SInv s₁ → s₁.hub.self = s.hub.self → t ≠ s₁.hub.usdc →
          LedgerSafe s₁.hub.usdc s₁.hub.self 0 op)
      (fun _ => amt) (fun _ => 0) (fun s s' => s.TokenCall F.F t op s') := by
  rintro s s' hI ⟨hop, hop0⟩ (⟨-, L', hL, rfl⟩ | ⟨hnt, s₁, L₂, h1, hL, h2⟩)
  · obtain ⟨hb, ha⟩ := hop s.ledger L' hL
    obtain ⟨i, -, -, k⟩ := ledger_slack amt _ _ hI trivial ⟨_, ⟨hb, ha⟩, rfl⟩
    exact ⟨i, rfl, rfl, k⟩
  · obtain ⟨i1, u1, a1, k1⟩ := F.skeeps _ _ hI h1
    have ht : t ≠ s₁.hub.usdc := by
      rw [u1]; intro he; exact hnt (Or.inl he)
    obtain ⟨hb, ha⟩ := hop0 s₁ i1 a1 ht s₁.ledger L₂ hL
    obtain ⟨i2, -, -, k2⟩ := ledger_slack 0 _ _ i1 trivial ⟨_, ⟨(by omega), ha⟩, rfl⟩
    obtain ⟨i3, u3, a3, k3⟩ := F.skeeps _ _ i2 h2
    refine ⟨i3, u3.trans u1, a3.trans a1, fun k hk => k3 k (k2 k ?_)⟩
    have := k1 (k + amt) hk
    unfold Slack at this ⊢
    simp only [HubChain.usdcNotes] at this ⊢
    omega

theorem LedgerSafe.mono {u h : Term} {a b : Nat} {op : Ledger → Option Ledger}
    (hs : LedgerSafe u h a op) (hab : a ≤ b) : LedgerSafe u h b op := by
  intro L L' hL
  obtain ⟨hb, ha⟩ := hs L L' hL
  exact ⟨by omega, ha⟩

/-! ### Note sums -/

theorem withTreePositionsFrom_filter_map {α β : Type} (q : α → Prop) [DecidablePred q] (g : α → β)
    (tn pos : Nat) (l : List α) :
    ((withTreePositionsFrom tn pos l).filter (fun e => decide (q e.2))).map (fun e => g e.2) =
      (l.filter (fun a => decide (q a))).map g := by
  induction l generalizing pos with
  | nil => rfl
  | cons a rest ih =>
    have := ih (pos + 1)
    simp only [withTreePositionsFrom, withPositionsFrom, List.map_cons] at this ⊢
    by_cases hq : q a <;> simp [hq, this]

/-- Crediting a batch adds the values of its notes in the hub's USDC to the USDC notes. -/
theorem usdcNotes_creditBatch (s : HubChain) (pres : List CommitmentPreimage) :
    ({ s with hub := { s.hub with pool := creditBatch s.hub.pool pres } } : HubChain).usdcNotes =
      ((pres.filter (fun pre => decide (pre.token = ⟨s.hub.usdc⟩))).map (·.value)).sum + s.usdcNotes := by
  simp only [HubChain.usdcNotes, creditBatch, List.map_append, List.sum_append]
  rw [show ((withTreePositionsFrom _ _ pres).filter (fun e => decide (e.2.token = (⟨s.hub.usdc⟩ : Token)))).map
      (·.2.value) = (pres.filter (fun pre => decide (pre.token = ⟨s.hub.usdc⟩))).map (·.value) from
    withTreePositionsFrom_filter_map (fun pre : CommitmentPreimage => pre.token = ⟨s.hub.usdc⟩)
      (·.value) _ _ pres]

theorem placedOf_cons (tn pos : Nat) (a : Option CommitmentPreimage) (rest : List (Option CommitmentPreimage)) :
    placedOf tn pos (a :: rest) = (a.map fun pre => ((tn, pos), pre)).toList ++ placedOf tn (pos + 1) rest := by
  cases a <;> rfl

theorem placedOf_filter_map (t : Token) (tn pos : Nat) (dec : List (Option CommitmentPreimage)) :
    ((placedOf tn pos dec).filter (fun e => decide (e.2.token = t))).map (·.2.value) =
      (((dec.filterMap id).filter (fun pre => decide (pre.token = t))).map (·.value)) := by
  induction dec generalizing pos with
  | nil => rfl
  | cons a rest ih =>
    rw [placedOf_cons, List.filter_append, List.map_append, ih (pos + 1)]
    cases a with
    | none => simp
    | some pre => by_cases hq : pre.token = t <;> simp [hq]

/-- The value of a pool's live notes in token `t`. -/
def poolNotes (ps : PoolState) (t : Token) : Nat := ((ps.live t).map (·.2.value)).sum

/-- Crediting a batch adds the values of its notes in token `t`. -/
theorem poolNotes_creditBatch (ps : PoolState) (pres : List CommitmentPreimage) (t : Token) :
    poolNotes (creditBatch ps pres) t =
      ((pres.filter (fun pre => decide (pre.token = t))).map (·.value)).sum + poolNotes ps t := by
  simp only [poolNotes, creditBatch, List.map_append, List.sum_append]
  rw [show ((withTreePositionsFrom _ _ pres).filter (fun e => decide (e.2.token = t))).map
      (·.2.value) = (pres.filter (fun pre => decide (pre.token = t))).map (·.value) from
    withTreePositionsFrom_filter_map (fun pre : CommitmentPreimage => pre.token = t) (·.value) _ _ pres]

/-- Crediting decoded leaves adds the values of the decoded notes in token `t`. -/
theorem poolNotes_creditLeaves (ps : PoolState) (leaves : List Term)
    (dec : List (Option CommitmentPreimage)) (hlen : dec.length = leaves.length) (t : Token) :
    poolNotes (creditLeaves ps leaves dec) t =
      (((dec.filterMap id).filter (fun pre => decide (pre.token = t))).map (·.value)).sum +
        poolNotes ps t := by
  unfold creditLeaves
  split
  · rename_i hl
    subst hl
    have : dec = [] := List.eq_nil_of_length_eq_zero (by rw [hlen]; rfl)
    subst this
    simp
  · simp only [poolNotes, List.map_append, List.sum_append]
    rw [show ((List.filterMap (fun e => e.2.map fun pre => (e.1, pre))
        (withTreePositionsFrom (insertTree ps.trees leaves.length) (insertStart ps.trees leaves.length)
          dec)).filter (fun e => decide (e.2.token = t))).map (·.2.value) = _ from
      placedOf_filter_map t _ _ dec]

theorem listSum_eq_sum (l : List Nat) : listSum l = l.sum := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [listSum, ih]

/-- Nullifying an accepted transaction lowers the live notes of its token by exactly the values
    of its inputs, and leaves every other token's notes alone. -/
theorem poolNotes_nullify (C : SoundCrypto) (a : CeremonyAccepted C) :
    ∃ w : TransactWitness a.tx.shape.nullifiers a.tx.shape.commitments,
      TransactCore C.crypto.sigOK w a.tx.pub ∧
      poolNotes a.ps w.token = (List.ofFn w.valueIn).sum + poolNotes a.ps' w.token ∧
      ∀ t, t ≠ w.token → poolNotes a.ps' t = poolNotes a.ps t := by
  obtain ⟨w, hC, ⟨rest, hrem, hlive⟩, hother⟩ := cctp_inputs_live C a
  refine ⟨w, hC, ?_, fun t ht => by simp only [poolNotes, hother t ht]⟩
  have := removeAll_sum (fun e : (Nat × Nat) × CommitmentPreimage => e.2.value) hrem
  simp only [listSum_eq_sum, transactSpentPositions, List.map_ofFn] at this
  simp only [poolNotes, hlive]
  rw [this]
  rfl

/-! ### One transaction's accounting -/

theorem decodes_map_hash {l : List CommitmentPreimage} {d : List (Option CommitmentPreimage)}
    (h : Decodes (l.map hashCommitment) d) : d.filterMap id = l := by
  induction l generalizing d with
  | nil =>
    obtain ⟨hlen, -⟩ := h
    cases d with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a rest ih =>
    obtain ⟨hlen, hall⟩ := h
    cases d with
    | nil => simp at hlen
    | cons o d =>
      have h0 := hall (hashCommitment a, o) (by simp)
      have hrest : Decodes (rest.map hashCommitment) d :=
        ⟨by simpa using hlen, fun x hx => hall x (by simp [hx])⟩
      cases o with
      | none => exact absurd rfl (h0 a)
      | some pre =>
        have : pre = a := hashCommitment_inj h0
        subst this
        rw [List.filterMap_cons_some (by rfl), ih hrest]

/-- What a transaction pays out in token `t`: its unshield value when it unshields `t`. -/
def HubTx.payoutIn {C : Crypto} (tx : HubTx C) (t : Token) : Nat :=
  if tx.kind ≠ .none ∧ (⟨tx.note.token⟩ : Token) = t then tx.note.value else 0

/-- **One transaction's accounting.** Under the circuit's core constraints and a deployed shape,
    for every token `t`, the decoded new notes in `t` plus the payout in `t` equal the inputs'
    value when `t` is the witness's token, and nothing otherwise. -/
theorem tx_account {C : Crypto} {ps : PoolState} {keys : Shape → Option VKey} {caller : Term}
    {tx : HubTx C} (hV : tx.Valid ps keys caller) (hS : DeployedShape tx.shape)
    {w : TransactWitness tx.shape.nullifiers tx.shape.commitments}
    (hC : TransactCore C.sigOK w tx.pub) {d : List (Option CommitmentPreimage)}
    (hd : Decodes tx.newCommitments d) (t : Token) :
    (((d.filterMap id).filter (fun pre => decide (pre.token = t))).map (·.value)).sum + tx.payoutIn t =
      if w.token = t then (List.ofFn w.valueIn).sum else 0 := by
  obtain ⟨-, hN8, -, hM4⟩ := hS
  have hcons : (List.ofFn w.valueIn).sum = (List.ofFn w.valueOut).sum := by
    rw [← listSum_eq_sum, ← listSum_eq_sum]
    apply no_wraparound_minting _ _ _ _ _ _ hC.balance
    · rw [List.length_ofFn]; exact hN8
    · rw [List.length_ofFn]; exact hM4
    · intro v hv
      obtain ⟨i, hiv⟩ := List.mem_ofFn.mp hv
      rw [← hiv]
      exact rangeCheck120_sound _ (hC.rangeIn i)
    · intro v hv
      obtain ⟨j, hjv⟩ := List.mem_ofFn.mp hv
      rw [← hjv]
      exact rangeCheck120_sound _ (hC.rangeOut j)
  let outPre : Fin tx.shape.commitments → CommitmentPreimage := fun j => ⟨w.npkOut j, w.token, w.valueOut j⟩
  have hcs : List.ofFn tx.pub.commitmentsOut = (List.ofFn outPre).map hashCommitment := by
    rw [List.map_ofFn]
    congr 1
    funext j
    exact hC.outputs j
  have htok : ∀ pre ∈ List.ofFn outPre, pre.token = w.token := by
    intro pre hpre
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hpre
    rfl
  have hval : ((List.ofFn outPre).map (·.value)) = List.ofFn w.valueOut := by
    rw [List.map_ofFn]; rfl
  obtain ⟨-, -, -, -, hU, -⟩ := hV
  unfold HubTx.newCommitments at hd
  by_cases hk : tx.kind = .none
  · rw [if_pos hk, hcs] at hd
    have hdd := decodes_map_hash hd
    simp only [HubTx.payoutIn, hk, ne_eq, not_true_eq_false, false_and, if_false, Nat.add_zero, hdd]
    by_cases ht : w.token = t
    · subst ht
      rw [if_pos rfl, List.filter_eq_self.mpr (fun pre hp => by simpa using htok pre hp), hval, hcons]
    · rw [if_neg ht, List.filter_eq_nil_iff.mpr (fun pre hp => by simpa [htok pre hp] using ht)]
      rfl
  · rw [if_neg hk, hcs, ← List.map_dropLast] at hd
    have hdd := decodes_map_hash hd
    rw [if_neg hk] at hU
    obtain ⟨hpos, -, -, -, hlast⟩ := hU
    rw [hcs, List.getLast?_map] at hlast
    have hne : List.ofFn outPre ≠ [] := by
      simp only [ne_eq, List.ofFn_eq_nil_iff]; omega
    rw [List.getLast?_eq_some_getLast hne, Option.map_some, Option.some.injEq] at hlast
    have hpre : (List.ofFn outPre).getLast hne = ⟨tx.hashedNpk caller, ⟨tx.note.token⟩, tx.note.value⟩ :=
      hashCommitment_inj hlast
    have hlt := htok _ (List.getLast_mem hne)
    rw [hpre] at hlt
    simp only at hlt
    have hsplit := List.dropLast_append_getLast hne
    simp only [hdd, HubTx.payoutIn, ne_eq, hk, not_false_eq_true, true_and]
    by_cases ht : w.token = t
    · subst ht
      rw [if_pos hlt, if_pos rfl,
        List.filter_eq_self.mpr (fun pre hp => by simpa using htok pre ((List.dropLast_sublist _).subset hp)),
        hcons, ← hval]
      conv_rhs => rw [← hsplit]
      rw [List.map_append, List.sum_append, hpre]
      simp
    · rw [if_neg (by rw [hlt]; exact ht), if_neg ht,
        List.filter_eq_nil_iff.mpr (fun pre hp => by simpa [htok pre ((List.dropLast_sublist _).subset hp)] using ht)]
      rfl

theorem decodes_append {l₁ l₂ : List Term} {d : List (Option CommitmentPreimage)}
    (h : Decodes (l₁ ++ l₂) d) :
    Decodes l₁ (d.take l₁.length) ∧ Decodes l₂ (d.drop l₁.length) := by
  obtain ⟨hlen, hall⟩ := h
  have hd : d = d.take l₁.length ++ d.drop l₁.length := (List.take_append_drop _ _).symm
  have hl1 : (d.take l₁.length).length = l₁.length := by
    simp only [List.length_take, List.length_append] at hlen ⊢; omega
  have hz : (l₁ ++ l₂).zip d = l₁.zip (d.take l₁.length) ++ l₂.zip (d.drop l₁.length) := by
    conv_lhs => rw [hd]
    exact List.zip_append hl1.symm
  refine ⟨⟨hl1, fun x hx => hall x (by rw [hz]; exact List.mem_append_left _ hx)⟩,
    ⟨?_, fun x hx => hall x (by rw [hz]; exact List.mem_append_right _ hx)⟩⟩
  simp only [List.length_drop, List.length_append] at hlen ⊢; omega

/-- The value of the decoded notes in token `t`. -/
def decodedIn (d : List (Option CommitmentPreimage)) (t : Token) : Nat :=
  (((d.filterMap id).filter (fun pre => decide (pre.token = t))).map (·.value)).sum

theorem decodedIn_append (d₁ d₂ : List (Option CommitmentPreimage)) (t : Token) :
    decodedIn (d₁ ++ d₂) t = decodedIn d₁ t + decodedIn d₂ t := by
  simp [decodedIn, List.filterMap_append, List.filter_append]

/-- **A validation run's accounting.** Validating and nullifying a batch on a pool with the
    invariants, under sound proofs and honest keys, lowers the notes of every token by exactly the
    decoded new notes in that token plus the batch's payouts in it. -/
theorem validateRun_account {C₀ : Crypto} (hC₀ : C₀.Sound) {keys : Shape → Option VKey}
    (hKeys : ∀ sh k, keys sh = some k → ceremonyOnly sh k) {caller : Term} {ps ps' : PoolState}
    {txs : List (HubTx C₀)} (h : ValidateRun keys caller ps txs ps')
    (hInv : PoolInvariants ps) {d : List (Option CommitmentPreimage)}
    (hd : Decodes (txs.map HubTx.newCommitments).flatten d) (t : Token) :
    poolNotes ps t = poolNotes ps' t + decodedIn d t + (txs.map (·.payoutIn t)).sum := by
  induction h generalizing d with
  | nil =>
    obtain ⟨hlen, -⟩ := hd
    cases d with
    | nil => simp [decodedIn]
    | cons _ _ => simp at hlen
  | cons hValid hNull hRest ih =>
    rename_i ps₀ ps₁ ps₂ tx rest
    simp only [List.map_cons, List.flatten_cons] at hd
    obtain ⟨hd₁, hd₂⟩ := decodes_append hd
    obtain ⟨-, -, -, -, -, k, hk, -⟩ := id hValid
    have hKey := hKeys _ _ hk
    have hk' : keys tx.shape = some (.ceremony tx.shape) := by rw [hk, hKey.1]
    have hInv₁ := nullify_preserves ⟨C₀, hC₀⟩ _ _ hInv ⟨_, _, _, hValid, hk', hNull⟩
    obtain ⟨w, hC, hdrop, hother⟩ :=
      poolNotes_nullify ⟨C₀, hC₀⟩ ⟨ps₀, hInv, keys, caller, tx, hValid, hk', ps₁, hNull⟩
    have hacc := tx_account hValid hKey.2 hC hd₁ t
    have hih := ih hInv₁ hd₂
    rw [← List.take_append_drop tx.newCommitments.length d, decodedIn_append]
    simp only [List.map_cons, List.sum_cons]
    by_cases ht : w.token = t
    · subst ht
      rw [if_pos rfl] at hacc
      rw [hdrop, hih]
      simp only [decodedIn] at *
      omega
    · rw [if_neg ht] at hacc
      rw [← hother t (Ne.symm ht), hih]
      simp only [decodedIn] at *
      omega

/-! ### Payouts and the local transact -/

/-- A local payout uses up exactly its USDC payout's worth of slack. -/
theorem payOut_slack (F : SFrame) {C : Crypto} (tx : HubTx C) :
    SStep (fun _ => tx.kind ≠ .none) (fun s => tx.payoutIn ⟨s.hub.usdc⟩) (fun _ => 0)
      (fun s s' => s.PayOut F.F tx s') := by
  rintro s _ hI hk ⟨-, s₁, h1, rfl⟩
  have hop : LedgerSafe s.hub.usdc s.hub.self (tx.payoutIn ⟨s.hub.usdc⟩)
      (fun L => L.transfer tx.note.token s.hub.self tx.note.npk tx.note.value) := by
    refine (transfer_safe _ _ _ _ _ _).mono ?_
    by_cases ht : tx.note.token = s.hub.usdc
    · simp [HubTx.payoutIn, hk, ht]
    · simp [ht]
  have hop0 : ∀ s₂ : HubChain, SInv s₂ → s₂.hub.self = s.hub.self → tx.note.token ≠ s₂.hub.usdc →
      LedgerSafe s₂.hub.usdc s₂.hub.self 0
        (fun L => L.transfer tx.note.token s.hub.self tx.note.npk tx.note.value) := by
    intro s₂ _ _ ht
    refine (transfer_safe _ _ _ _ _ _).mono ?_
    simp [ht]
  obtain ⟨i1, u1, a1, k1⟩ := tokenCall_slack F _ _ _ s s₁ hI ⟨hop, hop0⟩ h1
  refine ⟨⟨⟨congr_preserves _ _ i1.hub.pool ⟨rfl, rfl, rfl⟩, i1.hub.keys⟩, i1.wired, i1.links, i1.intents,
    i1.permits⟩, u1, a1, fun k hk => ?_⟩
  exact k1 k hk

theorem payRun_slack (F : SFrame) {C : Crypto} (txs : List (HubTx C)) :
    SStep (fun _ => True) (fun s => (txs.map (·.payoutIn ⟨s.hub.usdc⟩)).sum) (fun _ => 0)
      (fun s s' => PayRun F.F s txs s') := by
  intro s s' hI _ h
  revert hI
  induction h with
  | nil => intro hI; exact ⟨hI, rfl, rfl, fun k hk => by simpa using hk⟩
  | skip hNone _ ih =>
    intro hI
    obtain ⟨i, u, a, k⟩ := ih hI
    refine ⟨i, u, a, fun k' hk => k k' ?_⟩
    simpa [HubTx.payoutIn, hNone] using hk
  | pay hKind hPay _ ih =>
    intro hI
    obtain ⟨i1, u1, a1, k1⟩ := payOut_slack F _ _ _ hI hKind hPay
    obtain ⟨i2, u2, a2, k2⟩ := ih i1
    refine ⟨i2, u2.trans u1, a2.trans a1, fun k hk => k2 k ?_⟩
    dsimp only at k1 ⊢
    rw [u1]
    refine k1 _ ?_
    dsimp only at hk
    simp only [List.map_cons, List.sum_cons] at hk
    unfold Slack at hk ⊢
    simp only [Nat.add_eq] at hk ⊢
    omega

/-- **The local transact keeps the invariant and the slack.** -/
theorem localTransactBatch_slack (C : SoundCrypto) (F : SFrame) (caller : Term)
    (txs : List (HubTx C.crypto)) (dec : List (Option CommitmentPreimage)) :
    SPres fun s s' => s.LocalTransactBatch F.F caller txs dec s' := by
  rintro s _ hI ⟨-, -, -, ps₁, hval, s₂, hpay, hdec, rfl⟩
  have p1 := validateRun_preserves C _ _ _ _ hI.hub.pool ⟨hI.hub.keys, _, hval⟩
  have hacc := validateRun_account C.sound hI.hub.keys hval hI.hub.pool hdec ⟨s.hub.usdc⟩
  let s₀ : HubChain := { s with hub := { s.hub with guardOn := true, pool := ps₁ } }
  have i0 : SInv s₀ := ⟨⟨p1, hI.hub.keys⟩, hI.wired, hI.links, hI.intents, hI.permits⟩
  obtain ⟨i2, u2, a2, k2⟩ := payRun_slack F txs s₀ s₂ i0 trivial hpay
  have pfin := creditLeaves_preserves _ _ _ _ i2.hub.pool ⟨hdec, rfl⟩
  refine ⟨⟨⟨pfin, i2.hub.keys⟩, i2.wired, i2.links, i2.intents, i2.permits⟩, u2, a2, fun k hk => ?_⟩
  have h2 := k2 (k + decodedIn dec ⟨s.hub.usdc⟩) (by
    unfold Slack at hk ⊢
    change poolNotes ps₁ ⟨s.hub.usdc⟩ + (k + decodedIn dec ⟨s.hub.usdc⟩ +
      (txs.map (·.payoutIn ⟨s.hub.usdc⟩)).sum) ≤ s.ledger.balance s.hub.usdc s.hub.self
    change poolNotes s.hub.pool ⟨s.hub.usdc⟩ + k ≤ _ at hk
    omega)
  have hu : s₂.hub.usdc = s.hub.usdc := u2
  unfold Slack at h2 ⊢
  change poolNotes (creditLeaves s₂.hub.pool _ dec) ⟨s₂.hub.usdc⟩ + k ≤ s₂.ledger.balance s₂.hub.usdc s₂.hub.self
  change poolNotes s₂.hub.pool ⟨s₂.hub.usdc⟩ + _ ≤ _ at h2
  rw [poolNotes_creditLeaves _ _ _ hdec.1]
  simp only [hu] at h2 ⊢
  unfold decodedIn at h2
  omega

/-! ### Shields -/

theorem recordFee_slack (F : SFrame) (priv : Bool) (fees : List (Term × FeeLeg)) :
    SPres fun s s' => s.RecordFee F.F priv fees s' := by
  rintro s s' hI (⟨m, -, -, hf⟩ | ⟨-, rfl⟩)
  · have i0 : SInv { s with comps := s.comps.addPending (s.recordedRevenue priv fees) } :=
      ⟨⟨hI.hub.pool, hI.hub.keys⟩, hI.wired, hI.links, hI.intents, hI.permits⟩
    obtain ⟨i1, u1, a1, k1⟩ := F.skeeps _ _ i0 hf
    exact ⟨i1, u1, a1, fun k hk => k1 k hk⟩
  · exact ⟨hI, rfl, rfl, fun _ hk => hk⟩

/-- The USDC a shield request adds to the pool: its value net of fee, when it is in USDC. -/
def baseU (usdc : Term) (x : ShieldRequest × FeeLeg) : Nat :=
  if x.1.token = usdc then x.1.value.val - x.2.fee else 0

theorem shieldIn_slack (F : SFrame) (caller : Term) (integ : Option Term) (r : ShieldRequest)
    (leg : FeeLeg) :
    SStep (fun s => caller ≠ s.hub.self) (fun _ => 0) (fun s => baseU s.hub.usdc (r, leg))
      (fun s s' => s.ShieldIn F.F caller integ r leg s') := by
  rintro s s' hI hc ⟨-, -, -, priv, -, -, s₁, h1, hdelta, s₂, h2, s₃, h3, h4⟩
  -- the pull of the net value
  have hpull : SInv s₁ ∧ s₁.hub.usdc = s.hub.usdc ∧ s₁.hub.self = s.hub.self ∧
      ∀ k, Slack k s → Slack (k + baseU s.hub.usdc (r, leg)) s₁ := by
    by_cases hu : r.token = s.hub.usdc
    · rcases h1 with ⟨-, L', hL, rfl⟩ | ⟨hnt, -⟩
      · obtain ⟨hb, ha⟩ := transferFrom_safe s.hub.usdc s.hub.self _ _ _ _ _ s.ledger L' hL
        obtain ⟨i, -, -, -⟩ := ledger_slack 0 _ _ hI trivial ⟨_, ⟨(by simp only [hu] at hb hdelta ⊢; omega), ha⟩, rfl⟩
        refine ⟨i, rfl, rfl, fun k hk => ?_⟩
        unfold Slack at hk ⊢
        simp only [baseU, hu, if_true] at ⊢
        simp only [hu] at hdelta
        change s.usdcNotes + _ ≤ L'.balance s.hub.usdc s.hub.self
        omega
      · exact absurd (Or.inl hu) hnt
    · obtain ⟨i, u, a, k⟩ := tokenCall_slack F _ _ 0 s s₁ hI
        ⟨((transferFrom_safe _ _ _ _ _ _ _).mono (by simp [hc])), (fun s₄ _ _ ht => (transferFrom_safe _ _ _ _ _ _ _).mono (by simp [ht]))⟩ h1
      exact ⟨i, u, a, fun k' hk => by simpa [baseU, hu] using k k' (by simpa using hk)⟩
  obtain ⟨i1, u1, a1, k1⟩ := hpull
  have hc1 : caller ≠ s₁.hub.self := by rw [a1]; exact hc
  -- the protocol take, from the caller
  have hleg : ∀ (sa sb : HubChain) (dst : Term) (amt : Nat), SInv sa → caller ≠ sa.hub.self →
      sa.TokenCall F.F r.token (fun L => L.transferFrom r.token sa.hub.self caller dst amt) sb →
      SInv sb ∧ sb.hub.usdc = sa.hub.usdc ∧ sb.hub.self = sa.hub.self ∧ ∀ k, Slack k sa → Slack k sb := by
    intro sa sb dst amt ia hca hcall
    obtain ⟨i, u, a, k⟩ := tokenCall_slack F _ _ 0 sa sb ia
      ⟨((transferFrom_safe _ _ _ _ _ _ _).mono (by simp [hca])), (fun s₄ _ _ ht => (transferFrom_safe _ _ _ _ _ _ _).mono (by simp [ht]))⟩ hcall
    exact ⟨i, u, a, fun k' hk => k k' (by simpa using hk)⟩
  have h2' : SInv s₂ ∧ s₂.hub.usdc = s₁.hub.usdc ∧ s₂.hub.self = s₁.hub.self ∧
      ∀ k, Slack k s₁ → Slack k s₂ := by
    rcases h2 with ⟨-, rfl⟩ | ⟨-, h2⟩
    · exact ⟨i1, rfl, rfl, fun _ hk => hk⟩
    · rw [← a1] at h2; exact hleg _ _ _ _ i1 hc1 h2
  obtain ⟨i2, u2, a2, k2⟩ := h2'
  have hc2 : caller ≠ s₂.hub.self := by rw [a2]; exact hc1
  have h3' : SInv s₃ ∧ s₃.hub.usdc = s₂.hub.usdc ∧ s₃.hub.self = s₂.hub.self ∧
      ∀ k, Slack k s₂ → Slack k s₃ := by
    rcases h3 with ⟨-, rfl⟩ | ⟨i, -, -, h3⟩
    · exact ⟨i2, rfl, rfl, fun _ hk => hk⟩
    · rw [← a1, ← a2] at h3; exact hleg _ _ _ _ i2 hc2 h3
  obtain ⟨i3, u3, a3, k3⟩ := h3'
  obtain ⟨i4, u4, a4, k4⟩ := recordFee_slack F _ _ _ _ i3 h4
  exact ⟨i4, u4.trans (u3.trans (u2.trans u1)), a4.trans (a3.trans (a2.trans a1)),
    fun k hk => k4 _ (k3 _ (k2 _ (k1 k hk)))⟩

theorem shieldRun_slack (F : SFrame) (caller : Term) (integ : Option Term)
    (xs : List (ShieldRequest × FeeLeg)) :
    SStep (fun s => caller ≠ s.hub.self) (fun _ => 0) (fun s => (xs.map (baseU s.hub.usdc)).sum)
      (fun s s' => ShieldRun F.F caller integ s xs s') := by
  intro s s' hI hc h
  revert hI hc
  induction h with
  | nil => intro hI _; exact ⟨hI, rfl, rfl, fun k hk => by simpa using hk⟩
  | cons hIn _ ih =>
    intro hI hc
    obtain ⟨i1, u1, a1, k1⟩ := shieldIn_slack F _ _ _ _ _ _ hI hc hIn
    obtain ⟨i2, u2, a2, k2⟩ := ih i1 (by rw [a1]; exact hc)
    refine ⟨i2, u2.trans u1, a2.trans a1, fun k hk => ?_⟩
    have := k2 _ (k1 k hk)
    dsimp only at this ⊢
    rw [u1] at this
    simp only [List.map_cons, List.sum_cons]
    simpa [Nat.add_assoc] using this

theorem credited_usdc (usdc : Term) (xs : List (ShieldRequest × FeeLeg)) :
    (((xs.map fun x => (⟨x.1.npk, ⟨x.1.token⟩, x.1.value.val - x.2.fee⟩ : CommitmentPreimage)).filter
      (fun pre => decide (pre.token = ⟨usdc⟩))).map (·.value)).sum = (xs.map (baseU usdc)).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    by_cases hu : x.1.token = usdc
    · simp [baseU, hu, ih]
    · simp [baseU, hu, ih]

/-- **The local shield keeps the invariant and the slack**, for a caller that is not the pool. -/
theorem localShieldBatch_slack (F : SFrame) (caller : Term) (integ : Option Term)
    (reqs : List ShieldRequest) (legs : List FeeLeg) :
    SStep (fun s => caller ≠ s.hub.self) (fun _ => 0) (fun _ => 0)
      (fun s s' => s.LocalShieldBatch F.F caller integ reqs legs s') := by
  rintro s _ hI hc ⟨-, -, -, -, s₁, hrun, rfl⟩
  have i0 : SInv { s with hub := { s.hub with guardOn := true } } :=
    ⟨⟨hI.hub.pool, hI.hub.keys⟩, hI.wired, hI.links, hI.intents, hI.permits⟩
  obtain ⟨i1, u1, a1, k1⟩ := shieldRun_slack F _ _ _ _ _ i0 hc hrun
  refine ⟨⟨⟨creditBatch_preserves _ _ _ i1.hub.pool rfl, i1.hub.keys⟩, i1.wired, i1.links, i1.intents,
    i1.permits⟩, u1, a1, fun k hk => ?_⟩
  have h1 := k1 k hk
  have hu : s₁.hub.usdc = s.hub.usdc := u1
  unfold Slack at h1 ⊢
  change poolNotes (creditBatch s₁.hub.pool _) ⟨s₁.hub.usdc⟩ + k ≤ s₁.ledger.balance s₁.hub.usdc s₁.hub.self
  change poolNotes s₁.hub.pool ⟨s₁.hub.usdc⟩ + (k + ((reqs.zip legs).map (baseU s.hub.usdc)).sum) ≤ _ at h1
  rw [poolNotes_creditBatch, hu, credited_usdc]
  rw [hu] at h1
  omega

/-! ### The inbound shield -/

theorem LedgerSafe.some (u h : Term) : LedgerSafe u h 0 (fun L => some L) := by
  intro L L' hL; cases hL; exact ⟨by omega, id⟩

/-- Two ledger operations, each safe for holder `h`'s balance of `u` up to its own amount. -/
def LedgerSafe₂ (u h : Term) (a b : Nat) (op₁ op₂ : Ledger → Option Ledger) : Prop :=
  LedgerSafe u h a op₁ ∧ LedgerSafe u h b op₂

theorem LedgerSafe.bind {u h : Term} {a b : Nat} {op₁ : Ledger → Option Ledger}
    {op₂ : Ledger → Option Ledger} (hs : LedgerSafe₂ u h a b op₁ op₂) :
    LedgerSafe u h (a + b) (fun L => (op₁ L).bind op₂) := by
  obtain ⟨h₁, h₂⟩ := hs
  intro L L' hL
  simp only [Option.bind_eq_some_iff] at hL
  obtain ⟨L₁, hL₁, hL₂⟩ := hL
  obtain ⟨hb₁, ha₁⟩ := h₁ L L₁ hL₁
  obtain ⟨hb₂, ha₂⟩ := h₂ L₁ L' hL₂
  exact ⟨by omega, fun h0 => ha₂ (ha₁ h0)⟩

theorem payLeg_safe (u h treasury : Term) (leg : FeeLeg) :
    LedgerSafe u h (leg.armadaTake + leg.integratorFee) (fun L => payLeg L u h treasury leg) := by
  unfold payLeg
  refine LedgerSafe.bind ⟨?_, ?_⟩
  · by_cases h0 : leg.armadaTake = 0
    · simp only [h0, if_true]; exact (LedgerSafe.some u h).mono (by omega)
    · simp only [h0, if_false]; exact (transfer_safe u h u h treasury _).mono (by simp)
  · cases hi : leg.integrator with
    | some i =>
      by_cases h0 : leg.integratorFee = 0
      · simp only [h0, if_true]; exact (LedgerSafe.some u h).mono (by omega)
      · simp only [h0, if_false]; exact (transfer_safe u h u h i _).mono (by simp)
    | none =>
      by_cases h0 : leg.integratorFee = 0
      · simp only [h0, if_true]; exact (LedgerSafe.some u h).mono (by omega)
      · simp only [h0, if_false]; intro L L' hL; cases hL

/-- A fee split the pool accepts adds up to the fee, and the fee is at most the note's value. -/
theorem feeOK_split {s : HubChain} {priv : Bool} {value : Nat} {integ : Option Term} {leg : FeeLeg}
    (h : s.FeeOK priv value integ leg) : leg.armadaTake + leg.integratorFee = leg.fee ∧ leg.fee ≤ value := by
  unfold HubChain.FeeOK at h
  split at h
  · obtain ⟨h1, h2, h3⟩ := h; omega
  · split at h
    · obtain ⟨-, -, h1, -, h2⟩ := h; omega
    · obtain ⟨h1, h2, h3⟩ := h
      have := fee_conservation s.hub.pool.feeRatio value
      unfold shieldBase at this
      omega

theorem inboundFee_le {F : Frame} {caller : Term} {integ : Option Term} {value : Nat} {leg : FeeLeg}
    {s s' : HubChain} (h : s.InboundFee F caller integ value leg s') : leg.fee ≤ value := by
  obtain ⟨priv, -, hfee, -⟩ := h
  exact (feeOK_split hfee).2

theorem inboundFee_slack (F : SFrame) (caller : Term) (integ : Option Term) (value : Nat) (leg : FeeLeg) :
    SStep (fun _ => True) (fun _ => leg.fee) (fun _ => 0)
      (fun s s' => s.InboundFee F.F caller integ value leg s') := by
  rintro s s' hI - ⟨priv, -, hfee, L', hL, hrec⟩
  obtain ⟨hsplit, hle⟩ := feeOK_split hfee
  obtain ⟨hb, ha⟩ := payLeg_safe s.hub.usdc s.hub.self s.hub.treasury leg s.ledger L' hL
  obtain ⟨i1, -, -, k1⟩ := ledger_slack leg.fee _ _ hI trivial ⟨_, ⟨(by omega), ha⟩, rfl⟩
  obtain ⟨i2, u2, a2, k2⟩ := recordFee_slack F _ _ _ _ i1 hrec
  exact ⟨i2, u2, a2, fun k hk => k2 k (k1 k hk)⟩

theorem inboundRun_le {F : Frame} {caller : Term} {s s' : HubChain}
    {xs : List (Option Term × Nat × FeeLeg)} (h : InboundRun F caller s xs s') :
    ∀ x ∈ xs, x.2.2.fee ≤ x.2.1 := by
  induction h with
  | nil => simp
  | cons hFee _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact inboundFee_le hFee
    · exact ih x hx

theorem inboundRun_slack (F : SFrame) (caller : Term) (xs : List (Option Term × Nat × FeeLeg)) :
    SStep (fun _ => True) (fun _ => (xs.map (·.2.2.fee)).sum) (fun _ => 0)
      (fun s s' => InboundRun F.F caller s xs s') := by
  intro s s' hI _ h
  revert hI
  induction h with
  | nil => intro hI; exact ⟨hI, rfl, rfl, fun k hk => by simpa using hk⟩
  | cons hFee _ ih =>
    intro hI
    obtain ⟨i1, u1, a1, k1⟩ := inboundFee_slack F _ _ _ _ _ _ hI trivial hFee
    obtain ⟨i2, u2, a2, k2⟩ := ih i1
    refine ⟨i2, u2.trans u1, a2.trans a1, fun k hk => ?_⟩
    refine k2 k ?_
    refine k1 _ ?_
    dsimp only at hk ⊢
    simp only [List.map_cons, List.sum_cons] at hk
    unfold Slack at hk ⊢
    simp only [Nat.add_eq] at hk ⊢
    omega

/-- The pre-fee values of an inbound payload add up to the amount received. -/
theorem inboundValues_sum (received : Nat) (notes : List ShieldData) (hne : notes ≠ [])
    (h : ((notes.drop 1).map (fun n => n.value.val)).sum < received) :
    (inboundValues received notes).sum = received := by
  cases notes with
  | nil => exact absurd rfl hne
  | cons n rest =>
    simp only [inboundValues, List.sum_cons]
    simp only [List.drop_succ_cons, List.drop_zero] at h
    omega

theorem inboundValues_length (received : Nat) (notes : List ShieldData) :
    (inboundValues received notes).length = notes.length := by
  cases notes <;> simp [inboundValues]

theorem sum_split_fee (zs : List (ShieldData × Nat × FeeLeg)) (h : ∀ x ∈ zs, x.2.2.fee ≤ x.2.1) :
    (zs.map (·.2.1)).sum = (zs.map fun x => x.2.1 - x.2.2.fee).sum + (zs.map (·.2.2.fee)).sum := by
  induction zs with
  | nil => rfl
  | cons z rest ih =>
    have hz := h z (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **The inbound shield handler** consumes exactly the amount received from the slack: it pays
    each note's fee from the pool and credits the rest. -/
theorem handleShield_slack (F : SFrame) (caller : Term) (fin : Bool) (ex : Nat) (src : Domain)
    (body : BurnBody) (fee : Nat) (legs : List FeeLeg) :
    SStep (fun _ => True) (fun _ => body.amount - fee) (fun _ => 0)
      (fun s s' => s.HandleShield F.F caller fin ex src body fee legs s') := by
  rintro s _ hI - ⟨-, -, notes, -, -, -, -, hne, h10, -, -, -, -, hlen, s₁, hrun, rfl⟩
  have hall := inboundRun_le hrun
  obtain ⟨i1, u1, a1, k1⟩ := inboundRun_slack F _ _ _ _ hI trivial hrun
  have hvl : (inboundValues (body.amount - fee) notes).length = notes.length := inboundValues_length _ _
  let zs := notes.zip ((inboundValues (body.amount - fee) notes).zip legs)
  have hxs : (notes.map (·.integrator)).zip ((inboundValues (body.amount - fee) notes).zip legs) =
      zs.map fun x => (x.1.integrator, x.2) := by
    simp only [zs, List.zip_map_left]; rfl
  rw [hxs] at hall k1
  have hall' : ∀ x ∈ zs, x.2.2.fee ≤ x.2.1 := fun x hx => hall _ (List.mem_map_of_mem hx)
  have hsumv : (zs.map (·.2.1)).sum = body.amount - fee := by
    have h1 : zs.map (·.2.1) = ((zs.map Prod.snd).map Prod.fst) := by simp [List.map_map]
    have h2 : zs.map Prod.snd = (inboundValues (body.amount - fee) notes).zip legs :=
      List.map_snd_zip (by simp [List.length_zip, hvl])
    have h3 : ((inboundValues (body.amount - fee) notes).zip legs).map Prod.fst =
        inboundValues (body.amount - fee) notes := List.map_fst_zip (by omega)
    rw [h1, h2, h3, inboundValues_sum _ _ hne h10]
  have hsplit := sum_split_fee zs hall'
  refine ⟨⟨⟨creditBatch_preserves _ _ _ i1.hub.pool rfl, i1.hub.keys⟩, i1.wired, i1.links, i1.intents,
    i1.permits⟩, u1, a1, fun k hk => ?_⟩
  have hk1 := k1 (k + (zs.map fun x => x.2.1 - x.2.2.fee).sum) (by
    dsimp only at hk ⊢
    simp only [List.map_map, Function.comp_def]
    unfold Slack at hk ⊢
    omega)
  have hu : s₁.hub.usdc = s.hub.usdc := u1
  unfold Slack at hk1 ⊢
  change poolNotes (creditBatch s₁.hub.pool (creditedPreimages s.hub.usdc notes _ legs)) ⟨s₁.hub.usdc⟩ + k ≤
    s₁.ledger.balance s₁.hub.usdc s₁.hub.self
  change poolNotes s₁.hub.pool ⟨s₁.hub.usdc⟩ + _ ≤ _ at hk1
  rw [poolNotes_creditBatch, hu]
  rw [hu] at hk1
  have hcred : (((creditedPreimages s.hub.usdc notes (inboundValues (body.amount - fee) notes) legs).filter
      (fun pre => decide (pre.token = ⟨s.hub.usdc⟩))).map (·.value)).sum =
        (zs.map fun x => x.2.1 - x.2.2.fee).sum := by
    unfold creditedPreimages
    rw [List.filter_eq_self.mpr (fun pre hp => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp; simp),
      List.map_map]
    rfl
  rw [hcred]
  omega

/-! ### Delivery -/

theorem mint_effect {L L' : Ledger} {t m dst : Term} {amt : Nat} (h : L.mint t m dst amt = some L') :
    (∀ u hh, L'.balance u hh = if u = t ∧ hh = dst then L.balance u hh + amt else L.balance u hh) ∧
      L'.allowance = L.allowance := by
  simp only [Ledger.mint] at h
  split at h
  · cases h
    refine ⟨fun u hh => ?_, rfl⟩
    simp only [setBalance_balance]
    split_ifs with hc
    · obtain ⟨rfl, rfl⟩ := hc; rfl
    · rfl
  · cases h

/-- What Circle's receipt of `att` mints to the hub pool: a burn's amount net of the executed fee
    when the pool is its mint recipient, nothing otherwise. -/
def mintedToPool (s : HubChain) (att : Attestation) : Nat :=
  match att.msg with
  | .burn b => if b.body.mintRecipient.toAddress = s.hub.self then b.body.amount - att.feeExecuted else 0
  | .generic _ => 0

/-- **Circle's receipt.** With honest links Circle mints only the hub's USDC, so the receipt keeps
    the invariant and adds what it mints to the pool to the slack; it keeps Circle's TokenMessenger
    and MessageTransmitter. -/
theorem receive_slack {s : HubChain} {iris : Iris} {now : Nat} {caller : Term} {att : Attestation}
    {cc' : CircleChain} {L₁ : Ledger} (hI : SInv s)
    (h : s.circle.Receive s.ledger iris now caller att cc' L₁) :
    SInv { s with circle := cc', ledger := L₁ } ∧
      (∀ k, Slack k s → Slack (k + mintedToPool s att) { s with circle := cc', ledger := L₁ }) ∧
      cc'.tokenMessenger = s.circle.tokenMessenger ∧ cc'.messageTransmitter = s.circle.messageTransmitter := by
  cases hm : att.msg with
  | generic g =>
    obtain ⟨-, h⟩ := h
    rw [hm] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨⟨hI.hub.pool, hI.hub.keys⟩, hI.wired, hI.links, hI.intents, hI.permits⟩,
      fun k hk => by unfold Slack at hk ⊢; simp only [mintedToPool, hm, Nat.add_zero]; exact hk, rfl, rfl⟩
  | burn b =>
    have hmin : mintedToPool s att = if b.body.mintRecipient.toAddress = s.hub.self
        then b.body.amount - att.feeExecuted else 0 := by simp [mintedToPool, hm]
    rw [hmin]
    have hcc : cc'.tokenMessenger = s.circle.tokenMessenger ∧
        cc'.messageTransmitter = s.circle.messageTransmitter := by
      obtain ⟨-, h'⟩ := h
      rw [hm] at h'
      obtain ⟨-, -, tok, -, -, L₂, -, -, rfl⟩ := h'
      exact ⟨rfl, rfl⟩
    suffices hs : SInv { s with circle := cc', ledger := L₁ } ∧
        ∀ k, Slack k s → Slack (k + if b.body.mintRecipient.toAddress = s.hub.self
          then b.body.amount - att.feeExecuted else 0) { s with circle := cc', ledger := L₁ } from
      ⟨hs.1, hs.2, hcc⟩
    obtain ⟨-, h⟩ := h
    rw [hm] at h
    obtain ⟨-, -, tok, hlink, -, L₂, hmint, hfee, rfl⟩ := h
    have htok : tok = s.hub.usdc := by
      rcases hI.links _ _ _ hlink with h | h
      · exact h
      · simp [honest] at h
    subst htok
    have hb2 := (mint_effect hmint).1 s.hub.usdc s.hub.self
    have ha2 := (mint_effect hmint).2
    have hfee' : L₂.balance s.hub.usdc s.hub.self ≤ L₁.balance s.hub.usdc s.hub.self ∧
        L₁.allowance = L₂.allowance := by
      rcases hfee with ⟨-, rfl⟩ | ⟨-, hm2⟩
      · exact ⟨le_refl _, rfl⟩
      · refine ⟨?_, (mint_effect hm2).2⟩
        rw [(mint_effect hm2).1 s.hub.usdc s.hub.self]
        split_ifs <;> omega
    obtain ⟨hh, ⟨w1, w2, w3, w4, w5, w6⟩, hl, hi, hp⟩ := hI
    refine ⟨⟨⟨hh.pool, hh.keys⟩, ⟨w1, w2, w3, w4, fun sp => by rw [hfee'.2, ha2]; exact w5 sp, w6⟩,
      hl, hi, hp⟩, fun k hk => ?_⟩
    unfold Slack at hk ⊢
    change s.usdcNotes + _ ≤ L₁.balance s.hub.usdc s.hub.self
    have := hfee'.1
    rw [hb2] at this
    by_cases h2 : b.body.mintRecipient.toAddress = s.hub.self
    · rw [if_pos ⟨rfl, h2.symm⟩] at this
      rw [if_pos h2]
      omega
    · rw [if_neg (fun hc => h2 hc.2.symm)] at this
      rw [if_neg h2]
      omega

/-- The hub's shield handler runs only for its TokenMessenger or its hook router; under wiring, a
    caller that is neither a router nor Circle's TokenMessenger cannot run it. -/
theorem handleShield_caller {s s' : HubChain} {F : Frame} {caller : Term} {fin : Bool} {ex : Nat}
    {src : Domain} {body : BurnBody} {fee : Nat} {legs : List FeeLeg} (hI : SInv s)
    (h : s.HandleShield F caller fin ex src body fee legs s') :
    caller = s.circle.tokenMessenger ∨ ∃ rs, s.routers caller = some rs ∧
      rs.tokenMessenger = s.circle.tokenMessenger := by
  obtain ⟨w1, -, -, w4, -⟩ := hI.wired
  rcases h.1 with hc | hc
  · exact Or.inl (hc.trans w1)
  · exact Or.inr (w4 _ hc)

theorem relay_slack (F : SFrame) (iris : Iris) (now : Nat) (rt : Term) (att : Attestation)
    (legs : List FeeLeg) :
    SPres fun s s' => s.Relay F.F iris now rt att legs s' := by
  rintro s s' hI ⟨r, hr, hRL1, -, hacc, cc', L₁, hrecv, body, hbody, h⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hTM⟩ := hI.wired
  obtain ⟨i1, k1, hcTM, hcMT⟩ := receive_slack hI hrecv
  cases hmsg : att.msg with
  | burn b =>
    rw [hmsg] at hbody
    simp only [Message.hookBody, Option.some.injEq] at hbody
    subst hbody
    have hmin : mintedToPool s att = if b.body.mintRecipient.toAddress = s.hub.self
        then b.body.amount - att.feeExecuted else 0 := by simp [mintedToPool, hmsg]
    split at h
    · rename_i hto
      obtain ⟨i2, u2, a2, k2⟩ := handleShield_slack F _ _ _ _ _ _ _ _ _ i1 trivial h
      refine ⟨i2, u2, a2, fun k hk => k2 k ?_⟩
      have := k1 k hk
      rw [hmin, if_pos hto] at this
      exact this
    · subst h
      rename_i hto
      refine ⟨i1, rfl, rfl, fun k hk => ?_⟩
      have := k1 k hk
      rw [hmin, if_neg hto] at this
      simpa using this
  | generic g =>
    have hmin : mintedToPool s att = 0 := by simp [mintedToPool, hmsg]
    split at h
    · exfalso
      rcases handleShield_caller i1 h with hc | ⟨rs, hrs, hrsTM⟩
      · simp only at hc; rw [hcTM] at hc; rw [hc] at hr; rw [hr] at hTM; cases hTM
      · simp only at hrs hrsTM
        rw [hcTM] at hrsTM
        rw [hr] at hrs; cases hrs
        have h1 := hacc g hmsg
        rw [hmsg] at hRL1
        simp only [RouterRL1] at hRL1
        simp only [GenericRecipientAccepts, hRL1, Bytes32.toAddress_clean] at h1
        exact h1 hrsTM
    · subst h
      exact ⟨i1, rfl, rfl, fun k hk => by simpa [hmin] using k1 k hk⟩

theorem directReceive_slack (F : SFrame) (iris : Iris) (now : Nat) (caller : Term) (att : Attestation)
    (legs : List FeeLeg) :
    SPres fun s s' => s.DirectReceive F.F iris now caller att legs s' := by
  rintro s s' hI ⟨cc', L₁, hrecv, h⟩
  obtain ⟨i1, k1, hcTM, hcMT⟩ := receive_slack hI hrecv
  dsimp only at h
  cases hmsg : att.msg with
  | burn b =>
    rw [hmsg] at h; subst h
    exact ⟨i1, rfl, rfl, fun k hk => by have := k1 k hk; unfold Slack at this ⊢; omega⟩
  | generic g =>
    have hmin : mintedToPool s att = 0 := by simp [mintedToPool, hmsg]
    rw [hmsg] at h
    obtain ⟨-, h⟩ := h
    split at h
    · exfalso
      obtain ⟨body, -, hS⟩ := h
      obtain ⟨-, w2, w3, -, -⟩ := hI.wired
      rcases handleShield_caller i1 hS with hc | ⟨rs, hrs, -⟩
      · simp only at hc; rw [hcTM] at hc; exact w2 hc.symm
      · simp only at hrs; rw [w3] at hrs; cases hrs
    · subst h
      exact ⟨i1, rfl, rfl, fun k hk => by simpa [hmin] using k1 k hk⟩

/-- Under wiring, no account can call the hub's shield handler directly. -/
theorem handlerCall_impossible {s s' : HubChain} {F : Frame} {caller : Term} {fin : Bool} {ex : Nat}
    {src : Domain} {body : BurnBody} {fee : Nat} {legs : List FeeLeg} (hI : SInv s) (ha : s.Actor caller)
    (h : s.HandlerCall F caller fin ex src body fee legs s') : False := by
  obtain ⟨⟨hnr, -, -⟩, hS⟩ := h
  rcases handleShield_caller hI hS with hc | ⟨rs, hrs, -⟩
  · exact ha.2.2.2.2.1 hc
  · rw [hnr] at hrs; cases hrs

/-! ### The atomic unshield -/

/-- **The atomic unshield keeps the invariant and the slack**: it removes exactly the unshielded
    value from the USDC notes (beyond its change) and burns exactly that from the pool, and the
    approval it gives the TokenMessenger is consumed by the burn. -/
theorem atomicUnshield_slack (C : SoundCrypto) (caller o : Term) (tx : HubTx C.crypto) (d : Domain)
    (r : Term) (m : Nat) (n : Term) (rec : BurnRecord) (dec : List (Option CommitmentPreimage)) :
    SPres fun s s' => s.AtomicUnshield caller o tx d r m n rec dec s' := by
  rintro s _ hI ⟨-, -, -, -, hK, hTok, -, -, -, -, -, hV, -, ps₁, hNull, hTM, L₁, hApp, -, -, -, -, hbody,
    L₂, hBurn, hdec, rfl⟩
  obtain ⟨-, -, -, -, -, k, hk, -⟩ := id hV
  have hKey := hI.hub.keys _ _ hk
  have hk' : s.hub.verificationKeys tx.shape = some (.ceremony tx.shape) := by rw [hk, hKey.1]
  have p1 := nullify_preserves C _ _ hI.hub.pool ⟨_, _, _, hV, hk', hNull⟩
  obtain ⟨w, hC, hdrop, hother⟩ :=
    poolNotes_nullify C ⟨s.hub.pool, hI.hub.pool, _, caller, tx, hV, hk', ps₁, hNull⟩
  dsimp only at hdrop hother
  have hacc := tx_account hV hKey.2 hC hdec ⟨s.hub.usdc⟩
  have hpay : tx.payoutIn ⟨s.hub.usdc⟩ = tx.note.value := by simp [HubTx.payoutIn, hK, hTok]
  rw [hpay] at hacc
  -- the notes drop by the decoded change plus the value
  have hnotes : poolNotes s.hub.pool ⟨s.hub.usdc⟩ =
      poolNotes ps₁ ⟨s.hub.usdc⟩ + decodedIn dec ⟨s.hub.usdc⟩ + tx.note.value := by
    unfold decodedIn
    by_cases ht : w.token = ⟨s.hub.usdc⟩
    · rw [if_pos ht] at hacc
      rw [← ht] at hacc ⊢
      rw [hdrop]
      omega
    · rw [if_neg ht] at hacc
      rw [← hother _ (Ne.symm ht)]
      omega
  -- the burn
  unfold CircleChain.Burn at hBurn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, L₃, hTF, hB⟩ := hBurn
  rw [hbody] at hTF hB
  simp only at hTF hB
  have hAppBal := approve_balance hApp
  obtain ⟨hb3, -⟩ := transferFrom_safe s.hub.usdc s.hub.self _ _ _ _ _ L₁ L₃ hTF
  obtain ⟨-, -, -, -, -, -, -, -, hmin, -⟩ := hI.wired
  obtain ⟨hb2, -⟩ := (LedgerSafe.mono (b := 0) (burn_safe s.hub.usdc s.hub.self s.hub.usdc s.circle.minter
    tx.note.value) (by simp [Ne.symm hmin])) L₃ L₂ hB
  rw [if_pos ⟨rfl, rfl⟩] at hb3
  rw [hAppBal] at hb3
  -- allowances: the approval is consumed
  have hall : ∀ sp, L₂.allowance s.hub.usdc s.hub.self sp = 0 := by
    intro sp
    have h2 : L₂.allowance = L₃.allowance := by
      simp only [Ledger.burn] at hB
      split at hB
      · cases hB; rfl
      · cases hB
    have h1 : L₁.allowance s.hub.usdc s.hub.self sp = if sp = s.hub.tokenMessenger then tx.note.value else 0 := by
      simp only [Ledger.approve] at hApp
      split at hApp
      · cases hApp
        simp only [setAllowance_allowance, true_and]
        split_ifs <;> simp_all [hI.wired.2.2.2.2.1 sp]
      · cases hApp
    simp only [Ledger.transferFrom] at hTF
    split at hTF
    · rename_i hok
      cases hTF
      rw [h2]
      simp only [Ledger.transferEffect, setBalance_allowance, setAllowance_allowance, true_and]
      rw [hTM] at h1
      split_ifs with hsp
      · subst hsp; rw [h1, if_pos rfl]; omega
      · rw [h1, if_neg hsp]
    · cases hTF
  obtain ⟨hh, ⟨w1, w2, w3, w4, w5, w6⟩, hl, hi, hp⟩ := hI
  refine ⟨⟨⟨congr_preserves _ _ (creditLeaves_preserves _ _ _ _ p1 ⟨hdec, rfl⟩) ⟨rfl, rfl, rfl⟩, hh.keys⟩,
    ⟨w1, w2, w3, w4, hall, w6⟩, hl, hi, hp⟩, rfl, rfl, fun k hk => ?_⟩
  unfold Slack at hk ⊢
  change poolNotes (creditLeaves ps₁ _ dec) ⟨s.hub.usdc⟩ + k ≤ L₂.balance s.hub.usdc s.hub.self
  rw [poolNotes_creditLeaves _ _ _ hdec.1]
  change poolNotes s.hub.pool ⟨s.hub.usdc⟩ + k ≤ _ at hk
  unfold decodedIn at hnotes
  omega

/-! ### Aave and the vault -/

/-- An Aave operation that never lowers the pool's USDC balance, keeps its zero allowances, and
    keeps the spoke's address. -/
def AaveSafe (self₀ : Term) (op : Ledger → AaveState → Option (Ledger × AaveState)) : Prop :=
  ∀ s₁ : HubChain, SInv s₁ → s₁.hub.self = self₀ → ∀ L₂ a₂, op s₁.ledger s₁.yield.aave = some (L₂, a₂) →
    s₁.ledger.balance s₁.hub.usdc s₁.hub.self ≤ L₂.balance s₁.hub.usdc s₁.hub.self ∧
    ((∀ sp, s₁.ledger.allowance s₁.hub.usdc s₁.hub.self sp = 0) →
      ∀ sp, L₂.allowance s₁.hub.usdc s₁.hub.self sp = 0) ∧
    a₂.spoke = s₁.yield.aave.spoke

theorem aaveCall_slack (F : SFrame) (op : Ledger → AaveState → Option (Ledger × AaveState)) :
    SStep (fun s => AaveSafe s.hub.self op) (fun _ => 0) (fun _ => 0)
      (fun s s' => s.AaveCall F.F op s') := by
  rintro s s' hI hop ⟨s₁, L₂, a₂, h1, hop1, h2⟩
  obtain ⟨i1, u1, a1, k1⟩ := F.skeeps _ _ hI h1
  obtain ⟨hb, ha, hspoke⟩ := hop s₁ i1 a1 L₂ a₂ hop1
  obtain ⟨hh, ⟨w1, w2, w3, w4, w5, d1, d2, d3, d4, d5, d6⟩, hl, hi, hp⟩ := i1
  have i2 : SInv { s₁ with ledger := L₂, yield := { s₁.yield with aave := a₂ } } :=
    ⟨⟨hh.pool, hh.keys⟩, ⟨w1, w2, w3, w4, ha w5, d1, d2, d3, d4, by
      show s₁.hub.self ≠ a₂.spoke; rw [hspoke]; exact d5, d6⟩, hl, hi, hp⟩
  obtain ⟨i3, u3, a3, k3⟩ := F.skeeps _ _ i2 h2
  refine ⟨i3, u3.trans u1, a3.trans a1, fun k hk => k3 k ?_⟩
  have := k1 k hk
  unfold Slack at this ⊢
  change s₁.usdcNotes + k ≤ L₂.balance s₁.hub.usdc s₁.hub.self
  omega

theorem aaveSupply_safe (self₀ t vault : Term) (amt : Nat) (hv : vault ≠ self₀) :
    AaveSafe self₀ fun L a => aaveSupply L a t vault amt := by
  intro s₁ i1 hs L₂ a₂ h
  simp only [aaveSupply] at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨L₃, hL₃, rfl, rfl⟩ := h
    obtain ⟨hb, ha⟩ := (LedgerSafe.mono (b := 0) (transferFrom_safe s₁.hub.usdc s₁.hub.self t
      s₁.yield.aave.spoke vault s₁.yield.aave.spoke amt) (by simp [hs, hv])) _ _ hL₃
    exact ⟨by omega, ha, rfl⟩
  · cases h

theorem aaveWithdraw_safe (self₀ t vault : Term) (amt : Nat) :
    AaveSafe self₀ fun L a => aaveWithdraw L a t vault amt := by
  intro s₁ i1 _ L₂ a₂ h
  simp only [aaveWithdraw] at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨L₃, hL₃, rfl, rfl⟩ := h
    obtain ⟨-, -, -, -, -, -, -, -, -, d5, -⟩ := i1.wired
    obtain ⟨hb, ha⟩ := (LedgerSafe.mono (b := 0) (transfer_safe s₁.hub.usdc s₁.hub.self t
      s₁.yield.aave.spoke vault amt) (by simp [Ne.symm d5])) _ _ hL₃
    exact ⟨by omega, ha, rfl⟩
  · cases h

theorem mintShares_safe (u h share dst : Term) (n : Nat) :
    LedgerSafe u h 0 (fun L => some (mintShares L share dst n)) := by
  intro L L' hL
  cases hL
  refine ⟨?_, fun h0 sp => by simp only [mintShares, setBalance_allowance]; exact h0 sp⟩
  simp only [mintShares, setBalance_balance]
  split_ifs with hc
  · obtain ⟨rfl, rfl⟩ := hc; omega
  · omega

/-- A ledger step whose operation is `LedgerSafe … 0`, as a plain record update. -/
theorem ledgerStep_slack (op : Ledger → Option Ledger) :
    SStep (fun s => LedgerSafe s.hub.usdc s.hub.self 0 op) (fun _ => 0) (fun _ => 0)
      (fun s s' => ∃ L', op s.ledger = some L' ∧ s' = { s with ledger := L' }) := by
  rintro s _ hI hop ⟨L', hL, rfl⟩
  obtain ⟨hb, ha⟩ := hop s.ledger L' hL
  exact ledger_slack 0 _ _ hI trivial ⟨_, ⟨hb, ha⟩, rfl⟩

theorem vaultDeposit_slack (F : SFrame) (caller receiver : Term) (assets shares : Nat) :
    SStep (fun s => caller ≠ s.hub.self) (fun _ => 0) (fun _ => 0)
      (fun s s' => s.VaultDeposit F.F caller receiver assets shares s') := by
  rintro s _ hI hc ⟨-, -, -, minted, -, -, -, -, s₂, h2, s₃, h3, s₄, h4, rfl⟩
  obtain ⟨-, -, -, -, -, -, dv, -, -, -⟩ := hI.wired
  have hb0 : ∀ L₀ : Ledger, L₀ = (if s.yield.vault.totalSupply = 0 then
      mintShares s.ledger s.yield.vault.self lockedSharesHolder LOCKED_SHARES else s.ledger) →
      s.ledger.balance s.hub.usdc s.hub.self ≤ L₀.balance s.hub.usdc s.hub.self + 0 ∧
      ((∀ sp, s.ledger.allowance s.hub.usdc s.hub.self sp = 0) →
        ∀ sp, L₀.allowance s.hub.usdc s.hub.self sp = 0) := by
    intro L₀ hL₀
    by_cases hz : s.yield.vault.totalSupply = 0
    · rw [if_pos hz] at hL₀; subst hL₀
      exact mintShares_safe _ _ _ _ _ s.ledger _ rfl
    · rw [if_neg hz] at hL₀; subst hL₀
      exact ⟨by omega, id⟩
  obtain ⟨i1, -, -, k1⟩ := ledger_slack 0 _ _ hI trivial ⟨_, ⟨(hb0 _ rfl).1, (hb0 _ rfl).2⟩, rfl⟩
  obtain ⟨i2, u2, a2, k2⟩ := tokenCall_slack F _ _ 0 _ s₂ (by exact ⟨⟨i1.hub.pool, i1.hub.keys⟩, i1.wired,
      i1.links, i1.intents, i1.permits⟩)
    ⟨((transferFrom_safe _ _ _ _ _ _ _).mono (by simp [HubChain.setVault, hc])), (fun s₅ _ _ ht => (transferFrom_safe _ _ _ _ _ _ _).mono (by simp [ht]))⟩ h2
  have hv2 : s.yield.vault.self ≠ s₂.hub.self := by rw [a2]; exact Ne.symm dv
  obtain ⟨i3, u3, a3, k3⟩ := tokenCall_slack F _ _ 0 s₂ s₃ i2
    ⟨(approve_safe _ _ _ _ _ _ (Or.inr hv2)), (fun s₅ _ hs ht => approve_safe _ _ _ _ _ _ (Or.inr (by rw [hs]; exact hv2)))⟩ h3
  have hv3 : s.yield.vault.self ≠ s₃.hub.self := by rw [a3]; exact hv2
  obtain ⟨i4, u4, a4, k4⟩ := aaveCall_slack F _ s₃ s₄ i3 (aaveSupply_safe _ _ _ _ hv3) h4
  have hv4 : s.yield.vault.self ≠ s₄.hub.self := by rw [a4]; exact hv3
  obtain ⟨i5, -, -, k5⟩ := ledgerStep_slack _ _ _ i4 (mintShares_safe s₄.hub.usdc s₄.hub.self _ receiver shares) ⟨_, rfl, rfl⟩
  refine ⟨by exact ⟨⟨i5.hub.pool, i5.hub.keys⟩, i5.wired, i5.links, i5.intents, i5.permits⟩,
    u4.trans (u3.trans u2), a4.trans (a3.trans a2), fun k hk => ?_⟩
  exact k5 k (k4 k (k3 k (k2 k (k1 k hk))))

theorem burnShares_safe (u h share h' : Term) (n : Nat) :
    LedgerSafe u h (if share = u ∧ h' = h then n else 0) (fun L => burnShares L share h' n) := by
  intro L L' hL
  simp only [burnShares] at hL
  split at hL
  · cases hL
    refine ⟨?_, fun h0 sp => by simp only [setBalance_allowance]; exact h0 sp⟩
    simp only [setBalance_balance]
    by_cases hc : u = share ∧ h = h'
    · obtain ⟨rfl, rfl⟩ := hc; simp; omega
    · rw [if_neg hc]; split_ifs <;> omega
  · cases hL

theorem checkpoint_self {v v₁ : VaultState} {assets : Nat} {bps : Option Nat}
    (h : v.checkpoint assets bps = some v₁) : v₁.self = v.self := by
  unfold VaultState.checkpoint at h
  dsimp only at h
  split at h
  · cases h; rfl
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨b, -, rfl⟩ := h
    rfl

/-- The invariant survives replacing the vault's state by one with the same address. -/
theorem SInv.setVault {s : HubChain} {v : VaultState} (hI : SInv s) (hv : v.self = s.yield.vault.self) :
    SInv (s.setVault v) := by
  obtain ⟨hh, ⟨w1, w2, w3, w4, w5, d1, d2, d3, d4, d5⟩, hl, hi, hp⟩ := hI
  exact ⟨⟨hh.pool, hh.keys⟩, ⟨w1, w2, w3, w4, w5, d1, by show s.hub.self ≠ v.self; rw [hv]; exact d2,
    d3, d4, d5⟩, hl, hi, hp⟩

theorem settleFee_slack (F : SFrame) (now : Nat) :
    SPres fun s s' => s.SettleFee F.F now s' := by
  rintro s s' hI ⟨v₁, hcp, -, h⟩
  obtain ⟨-, -, -, -, -, -, dv, -, -, -⟩ := hI.wired
  have hv₁ := checkpoint_self hcp
  dsimp only at h
  split at h
  · subst h
    exact ⟨hI.setVault hv₁, rfl, rfl, fun _ hk => hk⟩
  · obtain ⟨s₂, h2, s₃, h3, s₅, h5, rfl⟩ := h
    obtain ⟨i2, u2, a2, k2⟩ := aaveCall_slack F _ _ s₂ (hI.setVault hv₁) (aaveWithdraw_safe _ _ _ _) h2
    have hv2 : s.yield.vault.self ≠ s₂.hub.self := by rw [a2]; exact Ne.symm dv
    obtain ⟨i3, u3, a3, k3⟩ := tokenCall_slack F _ _ 0 s₂ s₃ i2
      ⟨((transfer_safe _ _ _ _ _ _).mono (by simp [hv2])), (fun s₆ _ _ ht => (transfer_safe _ _ _ _ _ _).mono (by simp [ht]))⟩ h3
    have i4 : SInv (s₃.setVault { s₃.yield.vault with
        cumulativeProtocolFee := s₃.yield.vault.cumulativeProtocolFee +
          (v₁.accruedProtocolFee - v₁.cumulativeProtocolFee) }) :=
      ⟨⟨i3.hub.pool, i3.hub.keys⟩, i3.wired, i3.links, i3.intents, i3.permits⟩
    have h5' : SInv s₅ ∧ s₅.hub.usdc = s₃.hub.usdc ∧ s₅.hub.self = s₃.hub.self ∧
        ∀ k, Slack k s₃ → Slack k s₅ := by
      rcases h5 with ⟨-, rfl⟩ | ⟨m, -, -, -, h5⟩
      · exact ⟨i4, rfl, rfl, fun _ hk => hk⟩
      · obtain ⟨i, u, a, k⟩ := F.skeeps _ _ (by exact ⟨⟨i4.hub.pool, i4.hub.keys⟩, i4.wired, i4.links,
          i4.intents, i4.permits⟩) h5
        exact ⟨i, u, a, fun k' hk => k k' hk⟩
    obtain ⟨i5, u5, a5, k5⟩ := h5'
    refine ⟨⟨⟨i5.hub.pool, i5.hub.keys⟩, i5.wired, i5.links, i5.intents, i5.permits⟩,
      u5.trans (u3.trans u2), a5.trans (a3.trans a2), fun k hk => k5 k (k3 k (k2 k hk))⟩

theorem vaultRedeem_slack (F : SFrame) (now : Nat) (caller receiver owner : Term) (shares assets : Nat) :
    SStep (fun s => caller ≠ s.hub.self) (fun _ => 0) (fun _ => 0)
      (fun s s' => s.VaultRedeem F.F now caller receiver owner shares assets s') := by
  rintro s _ hI hc ⟨-, hpos, -, L₀, hL0, s₁, h1, -, L₂, hburn, s₃, h3, s₄, h4, rfl⟩
  obtain ⟨-, -, -, -, w5, -, dv, -, -, -⟩ := hI.wired
  -- the share owner is not the pool, or the share token is not USDC
  have hown : s.yield.vault.self ≠ s.hub.usdc ∨ owner ≠ s.hub.self := by
    by_contra hcon
    simp only [not_or, not_not] at hcon
    obtain ⟨hvu, hos⟩ := hcon
    rcases hL0 with ⟨hco, -⟩ | ⟨-, hle, -⟩
    · exact hc (hco.trans hos)
    · rw [hvu, hos, w5] at hle; omega
  have hb0 : s.ledger.balance s.hub.usdc s.hub.self ≤ L₀.balance s.hub.usdc s.hub.self + 0 ∧
      ((∀ sp, s.ledger.allowance s.hub.usdc s.hub.self sp = 0) →
        ∀ sp, L₀.allowance s.hub.usdc s.hub.self sp = 0) := by
    rcases hL0 with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
    · exact ⟨by omega, id⟩
    · refine ⟨by simp [Ledger.setAllowance], fun h0 sp => ?_⟩
      simp only [setAllowance_allowance]
      split_ifs with hcond
      · obtain ⟨hvu, hos, -⟩ := hcond
        rcases hown with h | h
        · exact absurd hvu.symm h
        · exact absurd hos.symm h
      · exact h0 sp
  obtain ⟨i0, -, -, k0⟩ := ledger_slack 0 _ _ hI trivial ⟨_, ⟨hb0.1, hb0.2⟩, rfl⟩
  obtain ⟨i1, u1, a1, k1⟩ := settleFee_slack F _ _ s₁ (by exact ⟨⟨i0.hub.pool, i0.hub.keys⟩, i0.wired,
    i0.links, i0.intents, i0.permits⟩) h1
  have hown1 : s.yield.vault.self ≠ s₁.hub.usdc ∨ owner ≠ s₁.hub.self := by rw [u1, a1]; exact hown
  obtain ⟨i2, -, -, k2⟩ := ledgerStep_slack _ _ _ i1 (LedgerSafe.mono (b := 0) (burnShares_safe s₁.hub.usdc s₁.hub.self _ owner shares)
    (by rcases hown1 with h | h <;> simp [h])) ⟨_, hburn, rfl⟩
  obtain ⟨i3, u3, a3, k3⟩ := aaveCall_slack F _ _ s₃ (by exact ⟨⟨i2.hub.pool, i2.hub.keys⟩, i2.wired,
    i2.links, i2.intents, i2.permits⟩) (aaveWithdraw_safe _ _ _ _) h3
  have hv1 : s.yield.vault.self ≠ s₁.hub.self := by rw [a1]; exact Ne.symm dv
  have hv3 : s.yield.vault.self ≠ s₃.hub.self := by rw [a3]; exact hv1
  obtain ⟨i4, u4, a4, k4⟩ := tokenCall_slack F _ _ 0 s₃ s₄ i3
    ⟨((transfer_safe _ _ _ _ _ _).mono (by simp [hv3])), (fun s₆ _ _ ht => (transfer_safe _ _ _ _ _ _).mono (by simp [ht]))⟩ h4
  refine ⟨⟨⟨i4.hub.pool, i4.hub.keys⟩, i4.wired, i4.links, i4.intents, i4.permits⟩,
    u4.trans (u3.trans u1), a4.trans (a3.trans a1), fun k hk => ?_⟩
  exact k4 k (k3 k (k2 k (k1 k (k0 k hk))))

theorem harvest_slack (F : SFrame) (now : Nat) :
    SPres fun s s' => s.Harvest F.F now s' := by
  rintro s _ hI ⟨-, i, -, -, s₁, h1, rfl⟩
  obtain ⟨i1, u1, a1, k1⟩ := settleFee_slack F _ _ s₁ (by exact ⟨⟨hI.hub.pool, hI.hub.keys⟩, hI.wired,
    hI.links, hI.intents, hI.permits⟩) h1
  exact ⟨⟨⟨i1.hub.pool, i1.hub.keys⟩, i1.wired, i1.links, i1.intents, i1.permits⟩, u1, a1,
    fun k hk => k1 k hk⟩

/-! ### The adapter, the gasless wrapper, owners -/

/-- The invariant survives changing the adapter's re-entrancy flag. -/
theorem SInv.setAdapterGuard {s : HubChain} (hI : SInv s) (g : Bool) :
    SInv (s.setAdapter { s.yield.adapter with guardOn := g }) :=
  ⟨⟨hI.hub.pool, hI.hub.keys⟩, hI.wired, hI.links, hI.intents, hI.permits⟩

theorem lendAndShield_slack (C : SoundCrypto) (F : SFrame) (tx : HubTx C.crypto) (npk ct : Term)
    (dec : List (Option CommitmentPreimage)) (legs : List FeeLeg) :
    SPres fun s s' => s.LendAndShield F.F tx npk ct dec legs s' := by
  rintro s _ hI ⟨-, -, -, -, -, -, -, -, s₁, h1, -, -, s₂, shares, h2, L₃, hApp, s₄, h4, rfl⟩
  obtain ⟨-, -, -, -, -, da, -, -, -, -⟩ := hI.wired
  obtain ⟨i1, u1, a1, k1⟩ := localTransactBatch_slack C F _ _ _ _ _ (hI.setAdapterGuard true) h1
  have hc1 : s.yield.adapter.self ≠ s₁.hub.self := by rw [a1]; exact Ne.symm da
  obtain ⟨i2, u2, a2, k2⟩ := vaultDeposit_slack F _ _ _ _ _ _ i1 hc1 h2
  have hc2 : s.yield.adapter.self ≠ s₂.hub.self := by rw [a2]; exact hc1
  obtain ⟨i3, -, -, k3⟩ := ledgerStep_slack _ _ _ i2 (approve_safe _ _ _ _ _ _ (Or.inr hc2)) ⟨_, hApp, rfl⟩
  obtain ⟨i4, u4, a4, k4⟩ := localShieldBatch_slack F _ _ _ _ _ _ i3 hc2 h4
  refine ⟨i4.setAdapterGuard false, u4.trans (u2.trans u1), a4.trans (a2.trans a1), fun k hk => ?_⟩
  exact k4 k (k3 k (k2 k (k1 k hk)))

theorem redeemAndShield_slack (C : SoundCrypto) (F : SFrame) (now : Nat) (tx : HubTx C.crypto)
    (npk ct fnpk fct : Term) (fee : Nat) (dec : List (Option CommitmentPreimage)) (legs : List FeeLeg) :
    SPres fun s s' => s.RedeemAndShield F.F now tx npk ct fnpk fct fee dec legs s' := by
  rintro s _ hI ⟨-, -, -, -, -, -, -, -, s₁, h1, -, -, L₂, hApp2, s₂, assets, h2, -, -, L₃, hApp3, s₄, h4, rfl⟩
  obtain ⟨-, -, -, -, -, da, -, -, -, -⟩ := hI.wired
  obtain ⟨i1, u1, a1, k1⟩ := localTransactBatch_slack C F _ _ _ _ _ (hI.setAdapterGuard true) h1
  have hc1 : s.yield.adapter.self ≠ s₁.hub.self := by rw [a1]; exact Ne.symm da
  obtain ⟨i1', -, -, k1'⟩ := ledgerStep_slack _ _ _ i1 (approve_safe _ _ _ _ _ _ (Or.inr hc1)) ⟨_, hApp2, rfl⟩
  obtain ⟨i2, u2, a2, k2⟩ := vaultRedeem_slack F _ _ _ _ _ _ _ _ i1' hc1 h2
  have hc2 : s.yield.adapter.self ≠ s₂.hub.self := by rw [a2]; exact hc1
  obtain ⟨i3, -, -, k3⟩ := ledgerStep_slack _ _ _ i2 (approve_safe _ _ _ _ _ _ (Or.inr hc2)) ⟨_, hApp3, rfl⟩
  obtain ⟨i4, u4, a4, k4⟩ := localShieldBatch_slack F _ _ _ _ _ _ i3 hc2 h4
  refine ⟨i4.setAdapterGuard false, u4.trans (u2.trans u1), a4.trans (a2.trans a1), fun k hk => ?_⟩
  exact k4 k (k3 k (k2 k (k1' k (k1 k hk))))

theorem gaslessShield_slack (F : SFrame) (now : Nat) (i : HubIntent) (legs : List FeeLeg) :
    SPres fun s s' => s.GaslessShield F.F now i legs s' := by
  rintro s s' hI ⟨-, -, hmem, -, -, s₂, h2, s₃, h3, h⟩
  obtain ⟨-, -, -, -, -, -, -, dg, -, -⟩ := hI.wired
  have hu : i.user ≠ s.hub.self := hI.intents i hmem
  obtain ⟨i2, u2, a2, k2⟩ := tokenCall_slack F _ _ 0 _ s₂
    (by exact ⟨⟨hI.hub.pool, hI.hub.keys⟩, hI.wired, hI.links, hI.intents, hI.permits⟩)
    ⟨(transferFrom_safe _ _ _ _ _ _ _).mono (by simp [hu]),
      fun s₅ _ _ ht => (transferFrom_safe _ _ _ _ _ _ _).mono (by simp [ht])⟩ h2
  have hg2 : s.gasless.self ≠ s₂.hub.self := by rw [a2]; exact Ne.symm dg
  have happ : LedgerSafe s₂.hub.usdc s₂.hub.self 0 (fun L =>
      (L.approve s.gasless.usdc s.gasless.self s.gasless.privacyPool 0).bind fun L₁ =>
        L₁.approve s.gasless.usdc s.gasless.self s.gasless.privacyPool
          ((i.reqs.map (·.value.val)).sum)) :=
    by simpa using LedgerSafe.bind ⟨(approve_safe _ _ _ _ _ 0 (Or.inr hg2)), (approve_safe _ _ _ _ _ _ (Or.inr hg2))⟩
  obtain ⟨i3, u3, a3, k3⟩ := tokenCall_slack F _ _ 0 s₂ s₃ i2 ⟨happ, (fun s₅ _ hs ht => by
      simpa using LedgerSafe.bind ⟨(approve_safe _ _ _ _ _ 0 (Or.inr (by rw [hs]; exact hg2))), (approve_safe _ _ _ _ _ _ (Or.inr (by rw [hs]; exact hg2)))⟩)⟩ h3
  have hg3 : s.gasless.self ≠ s₃.hub.self := by rw [a3]; exact hg2
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · obtain ⟨i4, u4, a4, k4⟩ := localShieldBatch_slack F _ _ _ _ _ _ i3 hg3 h
    exact ⟨i4, u4.trans (u3.trans u2), a4.trans (a3.trans a2), fun k hk => k4 k (k3 k (k2 k hk))⟩
  · obtain ⟨i4, u4, a4, k4⟩ := F.skeeps _ _ i3 h
    exact ⟨i4, u4.trans (u3.trans u2), a4.trans (a3.trans a2), fun k hk => k4 k (k3 k (k2 k hk))⟩

theorem ownerStep_slack (c : Term) (op : HubOwnerOp) :
    SPres fun s s' => op.KeyOK honest.keys ∧ op.HookOK honest s ∧ s.OwnerStep c op s' := by
  rintro s s' hI ⟨hk, hhook, hown⟩
  have hinv := ownerStep_preserves c op s s' hI.hub ⟨hk, hown⟩
  obtain ⟨-, -, rfl⟩ := hown
  obtain ⟨hh, ⟨w1, w2, w3, w4, w5, d⟩, hl, hi, hp⟩ := hI
  have hw4 : ∀ a, (op.apply s.hub).hookRouter = some a →
      ∃ rs, s.routers a = some rs ∧ rs.tokenMessenger = s.circle.tokenMessenger := by
    intro a ha
    cases op with
    | setHookRouter a' =>
      simp only [HubOwnerOp.apply, Option.some.injEq] at ha
      subst ha
      exact hhook rfl
    | _ => exact w4 a ha
  have hsame : (op.apply s.hub).tokenMessenger = s.hub.tokenMessenger ∧ (op.apply s.hub).usdc = s.hub.usdc ∧
      (op.apply s.hub).self = s.hub.self ∧ (op.apply s.hub).pool.live = s.hub.pool.live := by
    cases op <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := hsame
  refine ⟨⟨hinv, ⟨by simp only [h1]; exact w1, w2, w3, hw4, by simp only [h2, h3]; exact w5,
    by simp only [h3]; exact d⟩, by simp only [h2]; exact hl, by simp only [h3]; exact hi,
    by simp only [h3]; exact hp⟩, h2, h3, fun k hk => ?_⟩
  unfold Slack HubChain.usdcNotes at hk ⊢
  simp only [h2, h3, h4]
  exact hk

/-! ### Every hub transaction -/

theorem circleOp_fixed (op : CircleOp) (cc : CircleChain) :
    (op.apply cc).tokenMessenger = cc.tokenMessenger ∧
      (op.apply cc).messageTransmitter = cc.messageTransmitter ∧ (op.apply cc).minter = cc.minter := by
  cases op <;> exact ⟨rfl, rfl, rfl⟩

theorem ledgerOp_fixed {usdc : Term} (op : LedgerOp) (hop : op.Allowed usdc) (L : Ledger) (h : Term) :
    (op.apply L).balance usdc h = L.balance usdc h ∧ (op.apply L).allowance = L.allowance := by
  cases op with
  | setBlacklisted t a b => exact ⟨rfl, rfl⟩
  | setPaused t b => exact ⟨rfl, rfl⟩
  | rewriteBalances t f =>
    refine ⟨?_, rfl⟩
    simp only [LedgerOp.Allowed] at hop
    simp [LedgerOp.apply, Ne.symm hop]

/-- **Every hub transaction of the honest machine keeps the solvency invariant and the slack**,
    given a frame that does. -/
theorem exec_slack (C : SoundCrypto) (F : SFrame) (ctx : Ctx) :
    SPres fun s s' => ∃ tx : HubTxn C.crypto, s.Exec honest F.F ctx tx s' := by
  rintro s s' hI ⟨tx, h⟩
  cases tx with
  | localShield caller integ reqs legs =>
    exact localShieldBatch_slack F _ _ _ _ _ _ hI h.1.1 h.2
  | localTransact caller txs dec => exact localTransactBatch_slack C F _ _ _ _ _ hI h.2
  | atomicUnshield => exact atomicUnshield_slack C _ _ _ _ _ _ _ _ _ _ _ hI h.2.2
  | relay => exact relay_slack F _ _ _ _ _ _ _ hI h
  | directReceive => exact directReceive_slack F _ _ _ _ _ _ _ hI h.2
  | handlerCall => exact (handlerCall_impossible hI h.1 h.2).elim
  | lendAndShield => exact lendAndShield_slack C F _ _ _ _ _ _ _ hI h
  | redeemAndShield => exact redeemAndShield_slack C F _ _ _ _ _ _ _ _ _ _ _ hI h
  | vaultDeposit caller receiver assets shares =>
    exact vaultDeposit_slack F _ _ _ _ _ _ hI h.1.1 h.2
  | vaultRedeem caller receiver owner shares assets =>
    exact vaultRedeem_slack F _ _ _ _ _ _ _ _ hI h.1.1 h.2
  | harvest => exact harvest_slack F _ _ _ hI h
  | vaultOwner c op =>
    obtain ⟨-, h⟩ := h
    cases op with
    | setYieldFeeBps b =>
      obtain ⟨-, -, -, v₁, hcp, rfl⟩ := h
      have hv := checkpoint_self hcp
      exact ⟨hI.setVault hv, rfl, rfl, fun _ hk => hk⟩
    | setFeeModule a =>
      obtain ⟨v₁, hcp, rfl⟩ := h
      have hv := checkpoint_self hcp
      exact ⟨hI.setVault hv, rfl, rfl, fun _ hk => hk⟩
    | transferOwnership n =>
      obtain ⟨-, rfl⟩ := h
      exact ⟨hI.setVault rfl, rfl, rfl, fun _ hk => hk⟩
  | adapterOwner c op =>
    obtain ⟨-, h⟩ := h
    obtain ⟨-, -, -, -, -, da, -, -, -, -⟩ := hI.wired
    cases op with
    | setPrivacyPool a => subst h; exact ⟨⟨⟨hI.hub.pool, hI.hub.keys⟩, hI.wired, hI.links, hI.intents, hI.permits⟩, rfl, rfl, fun _ hk => hk⟩
    | transferOwnership n => obtain ⟨-, rfl⟩ := h; exact ⟨⟨⟨hI.hub.pool, hI.hub.keys⟩, hI.wired, hI.links, hI.intents, hI.permits⟩, rfl, rfl, fun _ hk => hk⟩
    | rescueTokens t d amt =>
      obtain ⟨L', hL, rfl⟩ := h
      obtain ⟨i, -, -, k⟩ := ledgerStep_slack _ _ _ hI ((transfer_safe _ _ _ _ _ _).mono (by simp [Ne.symm da])) ⟨_, hL, rfl⟩
      exact ⟨i, rfl, rfl, k⟩
  | owner => exact ownerStep_slack _ _ _ _ hI h
  | acceptOwnership =>
    obtain ⟨-, rfl⟩ := h
    exact ⟨⟨⟨hI.hub.pool, hI.hub.keys⟩, hI.wired, hI.links, hI.intents, hI.permits⟩, rfl, rfl, fun _ hk => hk⟩
  | gov => subst h; exact ⟨⟨⟨hI.hub.pool, hI.hub.keys⟩, hI.wired, hI.links, hI.intents, hI.permits⟩, rfl, rfl,
      fun _ hk => hk⟩
  | govWindDown => obtain ⟨-, rfl⟩ := h; exact ⟨⟨⟨hI.hub.pool, hI.hub.keys⟩, hI.wired, hI.links, hI.intents,
      hI.permits⟩, rfl, rfl, fun _ hk => hk⟩
  | syncRevenue => subst h; exact ⟨⟨⟨hI.hub.pool, hI.hub.keys⟩, hI.wired, hI.links, hI.intents, hI.permits⟩,
      rfl, rfl, fun _ hk => hk⟩
  | triggerWindDown => obtain ⟨-, -, -, rfl⟩ := h; exact ⟨⟨⟨hI.hub.pool, hI.hub.keys⟩, hI.wired, hI.links,
      hI.intents, hI.permits⟩, rfl, rfl, fun _ hk => hk⟩
  | signIntent signer i =>
    obtain ⟨hA, hu, rfl⟩ := h
    refine ⟨⟨⟨hI.hub.pool, hI.hub.keys⟩, hI.wired, hI.links, ?_, hI.permits⟩, rfl, rfl, fun _ hk => hk⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [hu]; exact hA.1
    · exact hI.intents j hj
  | signPermit signer pm =>
    obtain ⟨hA, hu, rfl⟩ := h
    refine ⟨⟨⟨hI.hub.pool, hI.hub.keys⟩, hI.wired, hI.links, hI.intents, ?_⟩, rfl, rfl, fun _ hk => hk⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [hu]; exact hA.1
    · exact hI.permits j hj
  | submitPermit pm =>
    obtain ⟨hmem, -, -, L', hL, rfl⟩ := h
    obtain ⟨i, -, -, k⟩ := ledgerStep_slack _ _ _ hI (approve_safe _ _ _ _ _ _ (Or.inr (hI.permits pm hmem))) ⟨_, hL, rfl⟩
    exact ⟨⟨⟨i.hub.pool, i.hub.keys⟩, i.wired, i.links, i.intents, i.permits⟩, rfl, rfl, k⟩
  | gaslessShield => exact gaslessShield_slack F _ _ _ _ _ hI h
  | transfer caller t dst amt =>
    obtain ⟨hA, L', hL, rfl⟩ := h
    obtain ⟨i, -, -, k⟩ := ledgerStep_slack _ _ _ hI ((transfer_safe _ _ _ _ _ _).mono (by simp [hA.1])) ⟨_, hL, rfl⟩
    exact ⟨i, rfl, rfl, k⟩
  | transferFrom caller t src dst amt =>
    obtain ⟨-, L', hL, rfl⟩ := h
    have h0 : (if t = s.hub.usdc ∧ src = s.hub.self then amt else 0) = 0 := by
      split_ifs with hc
      · obtain ⟨rfl, rfl⟩ := hc
        simp only [Ledger.transferFrom] at hL
        split at hL
        · rename_i hok
          have := hok.2.2
          rw [hI.wired.2.2.2.2.1] at this
          omega
        · cases hL
      · rfl
    obtain ⟨i, -, -, k⟩ := ledgerStep_slack _ _ _ hI ((transferFrom_safe _ _ _ _ _ _ _).mono (by rw [h0])) ⟨_, hL, rfl⟩
    exact ⟨i, rfl, rfl, k⟩
  | approve caller t sp amt =>
    obtain ⟨hA, L', hL, rfl⟩ := h
    obtain ⟨i, -, -, k⟩ := ledgerStep_slack _ _ _ hI (approve_safe _ _ _ _ _ _ (Or.inr hA.1)) ⟨_, hL, rfl⟩
    exact ⟨i, rfl, rfl, k⟩
  | foreignBurn burner txOrigin rec =>
    obtain ⟨hA, -, L', hBurn, rfl⟩ := h
    unfold CircleChain.Burn at hBurn
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, L₃, hTF, hB⟩ := hBurn
    obtain ⟨-, -, -, -, -, -, -, -, hmin, -⟩ := hI.wired
    have hs := LedgerSafe.bind ⟨(LedgerSafe.mono (b := 0) (transferFrom_safe s.hub.usdc s.hub.self
        rec.body.burnToken s.circle.tokenMessenger burner s.circle.minter rec.body.amount) (by simp [hA.1])), (LedgerSafe.mono (b := 0) (burn_safe s.hub.usdc s.hub.self rec.body.burnToken s.circle.minter
        rec.body.amount) (by simp [Ne.symm hmin]))⟩
    obtain ⟨i, -, -, k⟩ := ledgerStep_slack _ _ _ hI hs ⟨_, (by simp only [Option.bind_eq_some_iff]; exact ⟨L₃, hTF, hB⟩), rfl⟩
    exact ⟨⟨⟨i.hub.pool, i.hub.keys⟩, i.wired, i.links, i.intents, i.permits⟩, rfl, rfl, k⟩
  | sendGeneric => obtain ⟨-, -, rfl⟩ := h; exact ⟨⟨⟨hI.hub.pool, hI.hub.keys⟩, hI.wired, hI.links, hI.intents,
      hI.permits⟩, rfl, rfl, fun _ hk => hk⟩
  | circle op =>
    obtain ⟨hA, rfl⟩ := h
    obtain ⟨f1, f2, f3⟩ := circleOp_fixed op s.circle
    obtain ⟨hh, ⟨w1, w2, w3, w4, w5, d1, d2, d3, d4, d5, d6⟩, hl, hi, hp⟩ := hI
    refine ⟨⟨⟨hh.pool, hh.keys⟩, ⟨by show _ = (op.apply s.circle).tokenMessenger; rw [f1]; exact w1,
      by show (op.apply s.circle).tokenMessenger ≠ _; rw [f1, f2]; exact w2,
      by show s.routers (op.apply s.circle).messageTransmitter = none; rw [f2]; exact w3,
      by intro a ha; rw [show (op.apply s.circle).tokenMessenger = _ from f1]; exact w4 a ha,
      w5, d1, d2, d3, by show s.hub.self ≠ (op.apply s.circle).minter; rw [f3]; exact d4, d5,
      by show s.routers (op.apply s.circle).tokenMessenger = none; rw [f1]; exact d6⟩, ?_, hi, hp⟩,
      rfl, rfl, fun _ hk => hk⟩
    intro d t tok hlt
    cases op with
    | setLinkedToken d' t' l =>
      simp only [CircleOp.apply] at hlt
      split at hlt
      · cases l with
        | none => cases hlt
        | some tk => cases hlt; exact hA
      · exact hl d t tok hlt
    | _ => exact hl d t tok hlt
  | ledger op =>
    obtain ⟨⟨hA, -⟩, rfl⟩ := h
    obtain ⟨hb, ha⟩ := ledgerOp_fixed op hA s.ledger s.hub.self
    obtain ⟨i, -, -, k⟩ := ledger_slack 0 _ _ hI trivial ⟨_, ⟨(by rw [hb]; omega), (fun h0 sp => by rw [ha]; exact h0 sp)⟩, rfl⟩
    exact ⟨i, rfl, rfl, fun k' hk => k k' (by simpa using hk)⟩
  | aave op =>
    subst h
    have hsp : (op.apply s.yield.aave).spoke = s.yield.aave.spoke := by cases op <;> rfl
    obtain ⟨hh, ⟨w1, w2, w3, w4, w5, d1, d2, d3, d4, d5, d6⟩, hl, hi, hp⟩ := hI
    exact ⟨⟨⟨hh.pool, hh.keys⟩, ⟨w1, w2, w3, w4, w5, d1, d2, d3, d4,
      by show s.hub.self ≠ (op.apply s.yield.aave).spoke; rw [hsp]; exact d5, d6⟩, hl, hi, hp⟩,
      rfl, rfl, fun _ hk => hk⟩

/-! ### Frames, steps, the log -/

/-- Callback frames of every depth keep the solvency invariant and the slack. -/
theorem hubFrame_skeeps (C : SoundCrypto) (ctx : Ctx) :
    ∀ n, SPres (hubFrame (C := C.crypto) honest ctx n)
  | 0 => fun s s' hI h => by
      have h' : s' = s := h
      subst h'; exact ⟨hI, rfl, rfl, fun _ hk => hk⟩
  | n + 1 => fun s s' hI h => by
      induction h with
      | refl => exact ⟨hI, rfl, rfl, fun _ hk => hk⟩
      | tail _ hstep ih =>
        obtain ⟨i1, u1, a1, k1⟩ := ih
        obtain ⟨tx, hx⟩ := hstep
        obtain ⟨i2, u2, a2, k2⟩ := exec_slack C ⟨_, hubFrame_keeps C ctx n, hubFrame_skeeps C ctx n⟩ ctx
          _ _ i1 ⟨tx, hx⟩
        exact ⟨i2, u2.trans u1, a2.trans a1, fun k hk => k2 k (k1 k hk)⟩

/-- A hub transaction of the honest machine keeps the solvency invariant and the slack. -/
theorem hubStep_slack (C : SoundCrypto) (ctx : Ctx) :
    SPres fun s s' => ∃ tx : HubTxn C.crypto, HubChain.Step honest ctx s tx s' := by
  rintro s s' hI ⟨tx, n, hx⟩
  exact exec_slack C ⟨_, hubFrame_keeps C ctx n, hubFrame_skeeps C ctx n⟩ ctx _ _ hI ⟨tx, hx⟩

/-- Every hub state the honest machine's log records keeps the solvency invariant and a
    non-negative slack: the finalized snapshot and every pending state. -/
theorem hub_log_solvent (C : SoundCrypto) (σ : ReachableState (system C.crypto honest)) :
    (SInv σ.state.hub.snapshot ∧ Slack 0 σ.state.hub.snapshot) ∧
      ∀ x ∈ σ.state.hub.pending, SInv x.2 ∧ Slack 0 x.2 := by
  obtain ⟨σ, hr⟩ := σ
  have htrace : ∀ (ctx : Ctx) {s : HubChain} {l : List (HubTxn C.crypto × HubChain)},
      Trace (HubChain.Step honest ctx) s l → SInv s ∧ Slack 0 s → ∀ x ∈ l, SInv x.2 ∧ Slack 0 x.2 := by
    intro ctx s l h
    induction h with
    | nil => intro _ x hx; cases hx
    | cons hTx _ ih =>
      intro ⟨hI, hk⟩ x hx
      rcases hTx with h | h
      · obtain ⟨i1, -, -, k1⟩ := hubStep_slack C ctx _ _ hI ⟨_, h⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨i1, k1 0 hk⟩
        · exact ih ⟨i1, k1 0 hk⟩ x hx
      · subst h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hI, hk⟩
        · exact ih ⟨hI, hk⟩ x hx
  refine Machine.invariant (system C.crypto honest)
    (P := fun σ => (SInv σ.hub.snapshot ∧ Slack 0 σ.hub.snapshot) ∧
      ∀ x ∈ σ.hub.pending, SInv x.2 ∧ Slack 0 x.2) ?_ ?_ σ hr
  · rintro σ ⟨hpend, hfresh, hkeys, hlinks, hwired, -, -⟩
    obtain ⟨hpool, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hint, hperm, -⟩ := hfresh
    refine ⟨⟨⟨⟨by rw [hpool]; exact genesis_poolInvariants _, hkeys⟩, hwired rfl, hlinks,
      by rw [hint]; simp, by rw [hperm]; simp⟩, ?_⟩, by rw [hpend]; simp⟩
    unfold Slack HubChain.usdcNotes
    rw [hpool]
    simp [genesis]
  · rintro σ σ' ⟨hs, hp⟩ hstep
    have hcur : SInv σ.hub.current ∧ Slack 0 σ.hub.current := by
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
        · obtain ⟨i1, -, -, k1⟩ := hubStep_slack C _ _ _ hcur.1 ⟨tx, h⟩
          exact ⟨i1, k1 0 hcur.2⟩
        · rw [h]; exact hcur
    | hubFinalize k =>
      refine ⟨?_, fun x hx => hp x (List.mem_of_mem_drop hx)⟩
      show SInv (((σ.hub.pending.take k).getLast?.map Prod.snd).getD σ.hub.snapshot) ∧
        Slack 0 (((σ.hub.pending.take k).getLast?.map Prod.snd).getD σ.hub.snapshot)
      cases hl : (σ.hub.pending.take k).getLast? with
      | none => simpa using hs
      | some x => simpa using hp x (List.mem_of_mem_take (List.mem_of_getLast? hl))
    | hubReorg h' hReorg =>
      obtain ⟨hsnap, -, htr⟩ := hReorg
      exact ⟨hsnap ▸ hs, htrace _ htr (hsnap ▸ hs)⟩
    | clientTx => exact ⟨hs, hp⟩
    | clientFinalize => exact ⟨hs, hp⟩
    | clientReorg => exact ⟨hs, hp⟩
    | attestBurn => exact ⟨hs, hp⟩
    | attestGeneric => exact ⟨hs, hp⟩
    | reattest => exact ⟨hs, hp⟩
    | rotate => exact ⟨hs, hp⟩
    | tick => exact ⟨hs, hp⟩

end ArmadaLean.Cctp
