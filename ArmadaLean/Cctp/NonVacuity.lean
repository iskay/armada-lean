-- ABOUTME: Non-vacuity of the CCTP machine: a concrete initial system, and a run that delivers an inbound shield.
-- ABOUTME: From a fresh system a client shield is burned, finalized, attested and relayed, and the hub credits it.
/-
  ArmadaLean.Cctp.NonVacuity — the CCTP machine is not vacuous.

  Design record: model sheet v2.1 §7 (witness rules) and §15 (statement order, step 10a). A
  statement over the reachable states of `system C` would hold trivially if no initial state
  existed, or if no delivery could ever happen. This file builds one concrete initial system
  (`init0`) and one concrete run from it (`reach4`): a user's shield on the client chain, the
  client chain finalizing it, Iris attesting it STANDARD, and a relay through the hub router,
  after which the hub pool holds a live 100 USDC note backed by 100 USDC (`delivered4`). Every
  step is the machine's own step, checked by the kernel.
-/
import ArmadaLean.Cctp.System
import ArmadaLean.Cctp.Binding
import ArmadaLean.Cctp.HubInvariant

namespace ArmadaLean.Cctp.NonVacuity

open ArmadaLean.Cctp

/-- The ideal cryptography with a signature check that accepts everything and no forgeries. The
    inbound shield verifies no proof, so the run does not depend on the choice. -/
def C : Crypto := Crypto.ideal (fun _ _ _ => True) (fun _ => False)

def usdc : Term := .val 1
def hubPool : Term := .val 10
def hubTM : Term := .val 11
def hubMT : Term := .val 12
def hubMinter : Term := .val 13
def router : Term := .val 14
def treasury : Term := .val 15
def owner : Term := .val 16
def client : Term := .val 20
def clientTM : Term := .val 21
def clientMT : Term := .val 22
def clientMinter : Term := .val 23
def user : Term := .val 30
def vault : Term := .val 40
def adapter : Term := .val 41
def spoke : Term := .val 42
def registry : Term := .val 43
def hubWrapper : Term := .val 44
def clientWrapper : Term := .val 45
def hubDom : Domain := ⟨0⟩
def clientDom : Domain := ⟨1⟩

/-- The starting ledger of both chains: the user holds 100 USDC and has approved the client for
    it; the adapter's unlimited approval of the vault is in place. -/
def L0 : Ledger where
  balance := fun t h => if t = usdc ∧ h = user then 100 else 0
  blacklisted := fun _ _ => false
  paused := fun _ => false
  allowance := fun t o sp =>
    if t = usdc ∧ o = user ∧ sp = client then 100
    else if t = usdc ∧ o = adapter ∧ sp = vault then 2 ^ 256 - 1 else 0

/-- Circle's contracts on a chain at domain `d`: unpaused, every messenger registered, USDC linked
    to itself, generous limits, no minimum or fast fee. -/
def circleAt (d : Domain) (tm mt minter : Term) : CircleChain where
  domain := d
  tokenMessenger := tm
  messageTransmitter := mt
  minter := minter
  usedNonces := []
  paused := false
  denylist := fun _ => false
  remoteMessenger := fun _ => true
  linkedToken := fun _ t => if t = usdc then some t else none
  minterAllowance := fun _ => 10 ^ 12
  maxShieldNotes := 10
  burnLimit := fun _ => 10 ^ 12
  minFeeRate := fun _ => 0
  fastFee := fun _ => 0
  feeRecipient := .val 99

/-- A zero shield fee. -/
def zeroFee : FeeRatio := ⟨0, 1, by decide, by decide, by decide⟩

def hub0 : HubState where
  pool := genesis zeroFee
  self := hubPool
  owner := owner
  pendingOwner := none
  tokenMessenger := hubTM
  messageTransmitter := hubMT
  usdc := usdc
  localDomain := hubDom
  treasury := treasury
  remotePools := fun _ => .clean client
  remoteHookRouters := fun _ => .clean router
  hookRouter := some router
  adapterRegistry := none
  verificationKeys := fun _ => none
  feeModule := none
  pauseController := none
  defaultFinality := none
  blocklist := fun _ => false
  guardOn := false

def comps0 : Components where
  pause := fun _ => ⟨false, false, false, false, false⟩
  feeModule := fun _ => ⟨hubPool, vault, usdc, 1000, 604800, false⟩
  registry := fun _ => ⟨fun _ => false, fun _ => false, false⟩
  windDown := ⟨0, 0, 0, 0, .val 0, false, .val 0⟩

def yield0 : YieldState where
  adapter := ⟨adapter, owner, hubPool, usdc, vault, registry, false⟩
  vault := ⟨vault, owner, none, treasury, usdc, 1000, 0, 0, 0, 0, 0, 0, 0, false⟩
  aave := ⟨spoke, 0, false, false⟩

/-- The freshly deployed hub chain: a genesis pool at the hub's address, the router registered
    and wired to Circle, no fee module, registry or pause controller. -/
def h0 : HubChain where
  hub := hub0
  circle := circleAt hubDom hubTM hubMT hubMinter
  ledger := L0
  comps := comps0
  routers := fun a => if a = router then some ⟨router, hubMT, hubTM⟩ else none
  yield := yield0
  events := []
  burns := []
  generics := []
  gasless := ⟨hubWrapper, usdc, hubPool, fun _ => 0, [], [], []⟩

def client0 : ClientState where
  self := client
  owner := owner
  pendingOwner := none
  tokenMessenger := clientTM
  messageTransmitter := clientMT
  usdc := usdc
  localDomain := clientDom
  hubDomain := hubDom
  hubPool := .clean hubPool
  hookRouter := none
  hubHookRouter := .clean router
  defaultFinality := none
  wrapper := ⟨clientWrapper, fun _ => 0, [], [], []⟩

/-- The freshly deployed client chain at domain 1, pointing at the hub pool and the hub router. -/
def c0 : ClientChain where
  client := client0
  circle := circleAt clientDom clientTM clientMT clientMinter
  ledger := L0
  routers := fun _ => none
  burns := []
  generics := []

/-- The initial system: the hub at domain 0, one client at domain 1, no attestations, time 0. -/
def σ0 : System C where
  hub := ⟨h0, []⟩
  clients := fun d => if d = clientDom then some ⟨c0, []⟩ else none
  iris := ⟨0, []⟩
  now := 0

/-- The concrete system is an initial state of the machine, under every key policy (its hub holds
    no key). -/
theorem init0 {P : Policy} : (system C P).init σ0 := by
  have hlinks : ∀ (cc : CircleChain), (cc.linkedToken = fun _ t => if t = usdc then some t else none) →
      cc.LinksOK P usdc := by
    intro cc hcc d t tok h
    rw [hcc] at h
    simp only at h
    split at h
    · cases h; left; assumption
    · cases h
  have hwired : h0.Wired := by
    refine ⟨rfl, by decide, by simp [h0, circleAt, hubMT, router], ?_, ?_, by decide, by decide,
      by decide, by decide, by decide, by simp [h0, circleAt, hubTM, router]⟩
    · intro a ha
      simp only [h0, hub0, Option.some.injEq] at ha
      subst ha
      exact ⟨⟨router, hubMT, hubTM⟩, by simp [h0], rfl⟩
    · intro sp
      simp [h0, L0, hub0, usdc, hubPool, user, adapter]
  refine ⟨rfl, ?_, (fun _ _ h => by cases h), hlinks _ rfl, fun _ => hwired, rfl, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, rfl, ?_,
      rfl, rfl, rfl, rfl, ?_⟩
    · intro h; simp [σ0, h0, L0, yield0, usdc, vault]
    · intro a; rfl
    · simp [σ0, h0, L0, yield0, usdc, adapter, vault, user, client]
    · intro u; rfl
  · intro d c h
    simp only [σ0] at h
    split at h
    · cases h; subst_vars
      refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, hlinks _ rfl,
        fun _ => ⟨rfl, by decide, rfl, rfl, fun _ h => by cases h⟩, rfl, by decide⟩
    · cases h


/-- The user's note: 100 USDC to a canonical note key. -/
def note : ShieldData := ⟨.val 5, ⟨100, by decide⟩, .val 0, none⟩

/-- The burn the client shield creates. -/
def rec1 : BurnRecord where
  id := ⟨0⟩
  source := clientDom
  dest := hubDom
  destinationCaller := .clean router
  requested := .standard
  body := { burnToken := usdc, mintRecipient := .clean hubPool, amount := 100,
            messageSender := .clean client, maxFee := 0, hookData := .shield [note] }
  maxFee_lt := by decide

def tx1 : ClientTxn := .shield user user note 0 none rec1

def cL1 : Ledger :=
  (((L0.transferFrom usdc client user client 100).bind fun L => L.approve usdc client clientTM 100).bind
    fun L => (L.transferFrom usdc clientTM client clientMinter 100).bind fun L => L.burn usdc clientMinter 100).getD L0

def c1 : ClientChain := { c0 with ledger := cL1, burns := [rec1] }

/-- The note key is a canonical field element. -/
theorem canonical5 : Canonical (Term.val 5) := by
  intro n h; cases h; unfold p; decide

/-- The user's client shield succeeds and leaves the burn on the client chain. -/
theorem step1 {P : Policy} : ClientChain.Step P σ0.ctx c0 tx1 c1 := by
  have hA : c0.Actor user := by unfold ClientChain.Actor; decide
  refine ⟨hA, hA, ?_⟩
  show c0.Shield user user note 0 none rec1 c1
  refine ⟨by decide, by decide, by decide, by decide, ⟨by decide, canonical5⟩, trivial, cL1, ?_, rfl⟩
  refine ⟨rfl, _, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, by decide, rfl, by decide, by decide, Or.inl rfl, by decide, rfl,
    (by show [note].length ≤ 10; decide), _, rfl, rfl⟩


def chain1 : Chain ClientChain ClientTxn := (⟨c0, []⟩ : Chain ClientChain ClientTxn).submit tx1 c1

def σ1 : System C := σ0.setClient clientDom chain1

def σ2 : System C := σ1.setClient clientDom (chain1.finalize 1)

/-- Iris's STANDARD attestation of the burn: nonce 0, no fee, executed finality 2000. -/
def att : Attestation where
  msg := .burn rec1
  nonce := 0
  feeExecuted := 0
  executed := 2000
  expiry := none
  epoch := 0
  feeOK := by intro b h; cases h; exact ⟨Or.inl rfl, Nat.zero_le _⟩

def σ3 : System C := { σ2 with iris := ⟨0, [att]⟩ }

def leg0 : FeeLeg := ⟨0, 0, 0, none⟩

def tx4 : HubTxn C := .relay router att [leg0]

def hubCC0 : CircleChain := circleAt hubDom hubTM hubMT hubMinter

def hubCC1 : CircleChain :=
  { hubCC0.useNonce 0 with
    minterAllowance := fun t => if t = usdc then hubCC0.minterAllowance t - 100 else hubCC0.minterAllowance t }

def hubL1 : Ledger := (L0.mint usdc hubMinter hubPool 100).getD L0

def hs1 : HubChain := { h0 with circle := hubCC1, ledger := hubL1 }

def pres1 : List CommitmentPreimage := creditedPreimages usdc [note] (inboundValues 100 [note]) [leg0]

/-- The hub chain after the relay: the USDC minted to the pool and the note credited. -/
def h1 : HubChain :=
  { hs1 with hub := { hs1.hub with pool := creditBatch hs1.hub.pool pres1 },
             events := hs1.events ++ [batchEvent hs1.hub.pool pres1] }

/-- The relay through the hub router succeeds: Circle mints to the pool and the shield handler
    credits the note. -/
theorem hubStep {P : Policy} : HubChain.Step P σ3.ctx h0 tx4 h1 := by
  refine ⟨0, ?_⟩
  show h0.Relay (hubFrame (C := C) P σ3.ctx 0) σ3.ctx.iris σ3.ctx.now router att [leg0] h1
  refine ⟨⟨router, hubMT, hubTM⟩, rfl, rfl, rfl, ?_, hubCC1, hubL1, ?_, rec1.body, rfl, ?_⟩
  · intro g h; cases h
  · refine ⟨⟨List.mem_singleton.mpr rfl, rfl, rfl, Or.inr rfl, by simp [h0, circleAt], rfl⟩, ?_⟩
    exact ⟨Or.inl rfl, rfl, usdc, rfl, by decide, hubL1, rfl, Or.inl ⟨rfl, rfl⟩, rfl⟩
  · show hs1.HandleShield _ router _ _ _ _ _ _ h1
    have hFee : hs1.InboundFee (hubFrame (C := C) P σ3.ctx 0) router none 100 leg0 hs1 :=
      ⟨false, rfl, ⟨rfl, rfl, rfl⟩, hubL1, rfl, Or.inr ⟨Or.inl rfl, rfl⟩⟩
    refine ⟨Or.inr rfl, by decide, [note], rfl, by decide, rfl, ⟨_, rfl, rfl⟩, by decide, by decide,
      by decide, ?_, by decide, rfl, rfl, hs1, InboundRun.cons hFee (InboundRun.nil hs1), rfl⟩
    intro n hn
    simp only [List.mem_singleton] at hn
    subst hn
    exact canonical5

/-- The system after the relay. -/
def σ4 : System C := { σ3 with hub := σ3.hub.submit tx4 h1 }

/-- The system after the relay is reachable: shield, finalize, attest, relay. -/
theorem reach4 {P : Policy} : (system C P).Reachable σ4 := by
  refine ⟨σ0, init0, ?_⟩
  have s01 : System.Step P σ0 σ1 := System.Step.clientTx σ0 clientDom ⟨c0, []⟩ tx1 c1 rfl (Or.inl step1)
  have s12 : System.Step P σ1 σ2 := System.Step.clientFinalize σ1 clientDom chain1 1 rfl
  have s23 : System.Step P σ2 σ3 := by
    refine System.Step.attestBurn σ2 rec1 false att ⟨0, [att]⟩ ⟨rfl, rfl, ?_, by decide, by decide,
      ⟨Or.inr ⟨chain1.finalize 1, rfl, List.mem_singleton.mpr rfl⟩, by decide⟩, rfl⟩
    intro a ha
    simp [σ2, σ1, σ0, System.setClient] at ha
  have s34 : System.Step P σ3 σ4 := System.Step.hubTx σ3 tx4 h1 (Or.inl hubStep)
  exact ((((Relation.ReflTransGen.refl).tail s01).tail s12).tail s23).tail s34

/-- After the relay the hub pool holds the note: custody 100, real USDC balance 100, a live
    note. -/
theorem delivered4 :
    σ4.hub.current.hub.pool.held ⟨usdc⟩ = 100 ∧ σ4.hub.current.ledger.balance usdc hubPool = 100 ∧
      σ4.hub.current.hub.pool.live ⟨usdc⟩ ≠ [] := by
  simp only [σ4, Chain.current_submit]
  decide

/-- The machine has an initial state under every key policy. -/
theorem system_has_init (P : Policy) : ∃ σ : System C, (system C P).init σ := ⟨σ0, init0⟩

/-- An inbound shield can be delivered: some reachable state's hub pool holds a live note
    backed by real USDC. -/
theorem inbound_shield_can_be_delivered (P : Policy) :
    ∃ σ : System C, (system C P).Reachable σ ∧ σ.hub.current.hub.pool.held ⟨usdc⟩ = 100 ∧
      σ.hub.current.ledger.balance usdc hubPool = 100 ∧ σ.hub.current.hub.pool.live ⟨usdc⟩ ≠ [] :=
  ⟨σ4, reach4, delivered4⟩

/-! ### An accepted atomic unshield and a local payout

The evidence records of `ArmadaLean.Cctp.Binding` are inhabited: the hub of the run above, with
a degenerate key in every slot (neither binding statement depends on proof honesty) and 100
USDC in the pool, accepts an atomic unshield and pays out a local unshield. -/

/-- The hub of the non-vacuity run with a degenerate key in every slot and 100 USDC in the pool. -/
def hw : HubChain :=
  { h0 with
    hub := { h0.hub with verificationKeys := fun _ => some .degenerate }
    ledger := { L0 with balance := fun t h => if t = usdc ∧ (h = user ∨ h = hubPool) then 100 else 0 } }

/-- The shape with one nullifier and one commitment. -/
def shape11 : Shape := ⟨1, 1⟩

/-- The bound parameters of the atomic unshield: a NORMAL unshield of 50 to the pool itself,
    bound to recipient `user` on the client domain with `maxFee` 0. -/
def bpA : BoundParams :=
  ⟨0, some ⟨hubPool, 50⟩, none, cctpBinding user clientDom 0⟩

/-- The atomic unshield transaction. -/
def txA : HubTx C where
  shape := shape11
  pub := ⟨treeRoot TreeDepth [], hashBoundParams bpA, fun _ => .val 7,
          fun _ => commitment hubPool ⟨usdc⟩ 50⟩
  bp := bpA
  kind := .normal
  note := ⟨hubPool, usdc, 50⟩
  contextOK := true
  proof := ()

/-- The burn the atomic unshield creates. -/
def recA : BurnRecord where
  id := ⟨1⟩
  source := hubDom
  dest := clientDom
  destinationCaller := .clean router
  requested := .standard
  body := { burnToken := usdc, mintRecipient := .clean client, amount := 50,
            messageSender := .clean hubPool, maxFee := 0, hookData := .unshield ⟨user, .val 0⟩ }
  maxFee_lt := by decide

/-- The atomic unshield passes the hub's per-transaction checks (degenerate key). -/
theorem validA : txA.Valid hw.hub.pool hw.hub.verificationKeys user := by
  refine ⟨rfl, (fun a h => by cases h), ?_, rfl, ?_, _, rfl, trivial⟩
  · show treeRoot TreeDepth [] ∈ rootsAt genesisTrees 0
    simp [rootsAt, genesisTrees]
  · show (if UnshieldKind.normal = UnshieldKind.none then _ else _)
    rw [if_neg (by decide)]
    refine ⟨by decide, by intro n h; cases h; unfold p; decide, by decide, rfl, rfl⟩

/-- The ledger after the pool approves the TokenMessenger for the unshield. -/
def LA : Ledger := (hw.ledger.approve usdc hubPool hubTM 50).getD hw.ledger

/-- The hub accepts the atomic unshield. -/
theorem acceptedA : ∃ s', hw.AtomicUnshield user user txA clientDom user 0 (.val 0) recA [] s' := by
  have hN : ∃ ps₁, nullifyTx hw.hub.pool txA = some ps₁ := by
    simp only [nullifyTx, Option.map_eq_some_iff]
    exact ⟨_, _, rfl, rfl⟩
  obtain ⟨ps₁, hps₁⟩ := hN
  refine ⟨?_, rfl, ?_⟩
  rotate_left
  refine ⟨⟨⟨false, false, false, false, false⟩, rfl, rfl⟩, ?_⟩
  refine ⟨by decide, by decide, by decide, rfl, by decide, by decide, rfl, rfl, rfl, validA, by decide, ?_⟩
  refine ⟨ps₁, hps₁, rfl, ?_⟩
  refine ⟨LA, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · refine ⟨rfl, rfl, rfl, rfl, by decide, rfl, by decide, by decide, Or.inl rfl, by decide, rfl,
      trivial, _, rfl, ?_⟩
    rfl
  · refine ⟨⟨rfl, by simp [HubTx.newCommitments, txA]⟩, ?_⟩
    dsimp only
    exact rfl


/-- The bound parameters of a local NORMAL unshield of 30 to `user`. -/
def bpL : BoundParams := ⟨0, some ⟨user, 30⟩, none, .val 0⟩

/-- The local unshield transaction. -/
def txL : HubTx C where
  shape := shape11
  pub := ⟨treeRoot TreeDepth [], hashBoundParams bpL, fun _ => .val 8,
          fun _ => commitment user ⟨usdc⟩ 30⟩
  bp := bpL
  kind := .normal
  note := ⟨user, usdc, 30⟩
  contextOK := true
  proof := ()

/-- The callback frame that changes nothing. -/
def idFrame : Frame := fun s s' => s' = s

/-- The local unshield passes the hub's per-transaction checks (degenerate key). -/
theorem validL : txL.Valid hw.hub.pool hw.hub.verificationKeys user := by
  refine ⟨rfl, (fun a h => by cases h), ?_, rfl, ?_, _, rfl, trivial⟩
  · show treeRoot TreeDepth [] ∈ rootsAt genesisTrees 0
    simp [rootsAt, genesisTrees]
  · show (if UnshieldKind.normal = UnshieldKind.none then _ else _)
    rw [if_neg (by decide)]
    refine ⟨by decide, by intro n h; cases h; unfold p; decide, by decide, rfl, rfl⟩

/-- The ledger after the pool pays the local unshield. -/
def LL : Ledger := (hw.ledger.transfer usdc hubPool user 30).getD hw.ledger

/-- The hub pays out the local unshield. -/
theorem paidL : ∃ s', hw.PayOut idFrame txL s' := by
  refine ⟨?_, by decide, { hw with ledger := LL }, Or.inl ⟨Or.inl rfl, LL, rfl, rfl⟩, ?_⟩
  rotate_left
  dsimp only
  exact rfl

/-- An accepted NORMAL atomic unshield, as evidence. -/
noncomputable def atomicA : AcceptedAtomicNormal C :=
  ⟨⟨hw, acceptedA.choose, user, user, txA, clientDom, user, 0, .val 0, recA, [], acceptedA.choose_spec⟩, rfl⟩

/-- A paid local NORMAL unshield, as evidence. -/
noncomputable def payoutL : LocalNormalPayout C :=
  ⟨hw, paidL.choose, idFrame, user, txL, rfl, validL, paidL.choose_spec⟩


/-! ### A ceremony-key spend of a live note

`cctp_inputs_live` has no hypothesis, so the gate asks no witness of it. Its evidence type
`CeremonyAccepted` is inhabited by a real spend: a genesis pool with one shielded note, and a
transaction under the ideal cryptography and the ceremony key of its shape that spends that note
along a real Merkle path. -/

namespace Spend

/-- The ideal cryptography with a signature check that accepts everything, as sound cryptography. -/
def SC : SoundCrypto := ⟨Crypto.ideal (fun _ _ _ => True) (fun _ => False), Crypto.ideal_sound _ _⟩

/-- The note's token. -/
def tok : Token := ⟨.val 1⟩
/-- A zero shield fee. -/
def zeroFee : FeeRatio := ⟨0, 1, by decide, by decide, by decide⟩

/-- The note: 10 of `tok` under master key `((0, 0), 1)` and randomness 0. -/
def pre0 : CommitmentPreimage := ⟨npk (masterPublicKey (0, 0) 1) 0, tok, 10⟩

/-- A genesis pool with the note shielded. -/
def ps0 : PoolState := creditBatch (genesis zeroFee) [pre0]

/-- The pool satisfies the invariants. -/
theorem ps0_inv : PoolInvariants ps0 :=
  creditBatch_preserves [pre0] _ _ (genesis_poolInvariants zeroFee) rfl

/-- The note's leaf. -/
def leaf0 : Term := hashCommitment pre0
/-- The root of the tree holding the note's leaf. -/
def root0 : Term := treeRoot TreeDepth [leaf0]

/-- The witness that spends the note: its key, randomness and value, its Merkle path, one
    output of the same value. -/
def wit : TransactWitness 1 1 where
  token := tok
  publicKey := (0, 0)
  signature := (0, 0, 0)
  nullifyingKey := 1
  randomIn := fun _ => 0
  valueIn := fun _ => 10
  pathElements := fun _ => treePath TreeDepth [leaf0] 0
  leavesIndices := fun _ => 0
  npkOut := fun _ => .val 7
  valueOut := fun _ => 10

/-- Bound parameters with no unshield and no adapter. -/
def bp0 : BoundParams := ⟨0, none, none, .val 0⟩

/-- The transaction's public record. -/
def pub0 : TransactPublic 1 1 :=
  ⟨root0, hashBoundParams bp0, fun _ => nullifier (.val 1) 0, fun _ => commitment (.val 7) tok 10⟩

/-- 10 passes the 120-bit range check. -/
theorem range10 : RangeChecked120 10 := by
  have hz : ∀ n, bitsVal (List.replicate n false) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, bitsVal, ih]
  refine ⟨false :: true :: false :: true :: List.replicate 116 false, by simp, ?_⟩
  simp only [bitsVal, hz, Bool.toNat_false, Bool.toNat_true]

/-- The witness satisfies the circuit's core constraints. -/
theorem core0 : TransactCore SC.crypto.sigOK wit pub0 where
  merkle := fun _ => treePath_merkleProof TreeDepth [leaf0] 0 (by decide) rfl
  nullifiers := fun _ => rfl
  outputs := fun _ => rfl
  rangeIn := fun _ => range10
  rangeOut := fun _ => range10
  balance := rfl
  sig := trivial

/-- The transaction: one input, one output, no unshield, under the ideal proof. -/
def tx0 : HubTx SC.crypto where
  shape := ⟨1, 1⟩
  pub := pub0
  bp := bp0
  kind := .none
  note := ⟨.val 0, .val 1, 0⟩
  contextOK := true
  proof := ()

/-- Every slot holds the ceremony key of its own shape. -/
def keys0 : Shape → Option VKey := fun sh => some (.ceremony sh)

/-- The hub's per-transaction checks pass under the ceremony key. -/
theorem valid0 : tx0.Valid ps0 keys0 (.val 3) := by
  refine ⟨rfl, (fun a h => by cases h), ?_, rfl, ?_, _, rfl, ⟨pub0, wit, rfl, core0⟩⟩
  · show root0 ∈ rootsAt (insertLeaves genesisTrees [hashCommitment pre0]) 0
    rw [insertLeaves_rootsAt]
    simp [root0, leaf0, insertTree, genesisTrees, leavesAt]
  · show (if UnshieldKind.none = UnshieldKind.none then _ else _)
    rw [if_pos rfl]; rfl

/-- The nullification succeeds. -/
theorem nullified0 : ∃ ps', nullifyTx ps0 tx0 = some ps' := by
  simp only [nullifyTx, Option.map_eq_some_iff]
  exact ⟨_, _, rfl, rfl⟩

/-- The accepted spend, as evidence. -/
noncomputable def accepted0 : CeremonyAccepted SC :=
  ⟨ps0, ps0_inv, keys0, .val 3, tx0, valid0, rfl, nullified0.choose, nullified0.choose_spec⟩

/-- `CeremonyAccepted` is inhabited by a transaction that spends at least one note. -/
theorem ceremonyAccepted_spends : ∃ (C : SoundCrypto) (a : CeremonyAccepted C), 0 < a.tx.shape.nullifiers :=
  ⟨SC, accepted0, by decide⟩

end Spend

end ArmadaLean.Cctp.NonVacuity
