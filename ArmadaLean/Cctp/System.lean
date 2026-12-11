-- ABOUTME: The CCTP model's machine: the hub chain and the client chains as canonical logs, Iris, and the clock.
-- ABOUTME: Every transaction kind on each chain, its execution with callback frames by nesting depth, and the steps.
/-
  ArmadaLean.Cctp.System — the composed machine `Cctp.system` (model sheet v2.1 §4, §5).

  The system holds the hub chain and every client chain as canonical logs
  (`ArmadaLean.Cctp.Chain`), the attestation service and the clock. A transaction is one
  public entry point with its arguments and the choices the code leaves open (fee splits,
  ghost decodings, burn records). A transaction reads its own chain's state and the context:
  the attestations issued so far and the time, both read at execution time, so a reorg
  re-executes against the context of the reorg.

  Callback frames (model sheet v2.1 §5.0, decision RD-3 (a)). The hub's steps take a frame
  (`Frame`). `hubFrame P ctx n` is a frame of nesting depth at most `n`: depth zero changes
  nothing, depth `n + 1` is any sequence of hub transactions whose own frames have depth at
  most `n`. A step succeeds at some depth (`HubChain.Step`), so every finite nesting is
  covered, and the definition is plain recursion on `n`. A frame may run any hub
  transaction, not only those an untrusted callee could submit: a superset of the real
  behaviours, which keeps every safety statement sound. Client chains need no frames
  (`ArmadaLean.Cctp.Delivery`).

  Policy (model sheet v2.1 §15). The machine takes a `Policy`: the verification keys a freshly
  deployed hub may hold and the owner's `setVerificationKey` may install (`KeyPolicy`), and
  whether Circle may link a remote token to anything but the chain's own USDC, also inside
  callback frames, and whether the hub is wired to Circle (`HubChain.Wired`: its TokenMessenger
  is Circle's, its hook router unset or a deployed router wired to Circle, the pool holding no
  USDC allowances, distinct contract addresses, and `setHookRouter` installing only such a
  router), every client chain likewise (`ClientChain.Wired`). `adversarial` is the adversarial owner
  and Circle (stages D and E, bug replays TRUST-02, DEBIT-01 and N-1); `honest` is the machine of
  stage C.

  Actors (model sheet v2.1 §15). A transaction's caller, burner, sender, signer or origin is an
  account, never one of the system's own contracts (`HubChain.Actor`, `ClientChain.Actor`): a
  contract acts only through its own code, which the steps model. Untrusted contracts (tokens,
  the fee module, the registry, a pause controller) remain free to act as themselves.

  Environment limits read here: a ledger change never touches the vault's share token and
  never rewrites the chain's stored USDC (model sheet departure X-25); Iris attests only
  burns and generic messages its source chain holds (canonical) or has finalized.
-/
import ArmadaLean.Machine
import ArmadaLean.Cctp.Chain
import ArmadaLean.Cctp.HubGasless
import ArmadaLean.Cctp.HubYield
import ArmadaLean.Cctp.Delivery
import ArmadaLean.Cctp.Actors
import ArmadaLean.Cctp.Env

namespace ArmadaLean.Cctp

/-- What a transaction reads beyond its chain's state: the attestation service and the time. -/
structure Ctx where
  iris : Iris
  now : Nat

/-- Which verification key a slot may hold. -/
abbrev KeyPolicy := Shape → VKey → Prop

/-- Every key allowed: the adversarial owner. -/
def anyKey : KeyPolicy := fun _ _ => True

/-- A circuit shape the ceremony produced keys for: 1 to 8 inputs and 1 to 4 outputs (the
    circuits `main_1x1` to `main_8x4` of armada-circuits; the bound PR #1's
    `transact_value_conserved` needs, so the circuit's mod-`p` balance is an integer balance). -/
def DeployedShape (sh : Shape) : Prop :=
  1 ≤ sh.nullifiers ∧ sh.nullifiers ≤ 8 ∧ 1 ≤ sh.commitments ∧ sh.commitments ≤ 4

/-- Only the ceremony key of the slot's own shape, for a shape the ceremony produced. -/
def ceremonyOnly : KeyPolicy := fun sh k => k = .ceremony sh ∧ DeployedShape sh

/-- The keys a hub owner step installs are allowed by `P`. -/
def HubOwnerOp.KeyOK (P : KeyPolicy) : HubOwnerOp → Prop
  | .setVerificationKey sh k => P sh k
  | _ => True

/-- Every key in a hub's registry is allowed by `P`. -/
def HubChain.KeysOK (P : KeyPolicy) (s : HubChain) : Prop :=
  ∀ sh k, s.hub.verificationKeys sh = some k → P sh k

/-- The machine's policy: which keys the hub may hold, whether Circle may link a remote token to a
    local token other than the chain's USDC, and whether the hub is wired to Circle. -/
structure Policy where
  keys : KeyPolicy
  foreignLinks : Bool
  wired : Bool

/-- The adversarial owner and Circle. -/
def adversarial : Policy := ⟨anyKey, true, false⟩

/-- Ceremony keys only, Circle links remote tokens only to the chain's USDC, and the hub is wired
    to Circle. -/
def honest : Policy := ⟨ceremonyOnly, false, true⟩

/-- The hub is wired to Circle: its TokenMessenger is Circle's and distinct from Circle's
    MessageTransmitter (finding N-1), Circle's MessageTransmitter is not a router (two contracts
    never share an address), its hook router is unset or a deployed router wired to Circle's
    TokenMessenger (finding N-10), the pool holds no
    USDC allowance to anyone, and the pool's address is none of the other contracts that pay out
    tokens: the yield adapter, the vault, the gasless wrapper, Circle's minter and the Aave spoke,
    and Circle's TokenMessenger is not a router either (model sheet v2.1 §6 stage C, the wiring
    hypothesis). -/
def HubChain.Wired (s : HubChain) : Prop :=
  s.hub.tokenMessenger = s.circle.tokenMessenger ∧
  s.circle.tokenMessenger ≠ s.circle.messageTransmitter ∧
  s.routers s.circle.messageTransmitter = none ∧
  (∀ a, s.hub.hookRouter = some a →
    ∃ rs, s.routers a = some rs ∧ rs.tokenMessenger = s.circle.tokenMessenger) ∧
  (∀ sp, s.ledger.allowance s.hub.usdc s.hub.self sp = 0) ∧
  s.hub.self ≠ s.yield.adapter.self ∧ s.hub.self ≠ s.yield.vault.self ∧
  s.hub.self ≠ s.gasless.self ∧ s.hub.self ≠ s.circle.minter ∧ s.hub.self ≠ s.yield.aave.spoke ∧
  s.routers s.circle.tokenMessenger = none

/-- A wired hub's owner installs only a deployed router wired to Circle's TokenMessenger as the
    hook router. -/
def HubOwnerOp.HookOK (P : Policy) (s : HubChain) : HubOwnerOp → Prop
  | .setHookRouter a => P.wired = true →
      ∃ rs, s.routers a = some rs ∧ rs.tokenMessenger = s.circle.tokenMessenger
  | _ => True

/-- A client chain is wired to Circle: its TokenMessenger is Circle's and distinct from Circle's
    MessageTransmitter (the client-side twin of finding N-1), neither of Circle's two is a router,
    and its hook router is unset or a deployed router wired to Circle's TokenMessenger (the
    client-side twin of finding N-10). -/
def ClientChain.Wired (s : ClientChain) : Prop :=
  s.client.tokenMessenger = s.circle.tokenMessenger ∧
  s.circle.tokenMessenger ≠ s.circle.messageTransmitter ∧
  s.routers s.circle.messageTransmitter = none ∧ s.routers s.circle.tokenMessenger = none ∧
  (∀ a, s.client.hookRouter = some a →
    ∃ rs, s.routers a = some rs ∧ rs.tokenMessenger = s.circle.tokenMessenger)

/-- A wired client's owner installs only a deployed router wired to Circle's TokenMessenger as
    the hook router. -/
def ClientOwnerOp.HookOK (P : Policy) (s : ClientChain) : ClientOwnerOp → Prop
  | .setHookRouter a => P.wired = true →
      ∃ rs, s.routers a = some rs ∧ rs.tokenMessenger = s.circle.tokenMessenger
  | _ => True

/-- A link of a remote token to local token `tok` on a chain whose USDC is `usdc` is allowed. -/
def Policy.LinkOK (P : Policy) (usdc tok : Term) : Prop := tok = usdc ∨ P.foreignLinks = true

/-- A Circle change is allowed on a chain whose USDC is `usdc`. -/
def CircleOp.Allowed (P : Policy) (usdc : Term) : CircleOp → Prop
  | .setLinkedToken _ _ (some tok) => P.LinkOK usdc tok
  | _ => True

/-- Every link Circle holds on a chain is allowed. -/
def CircleChain.LinksOK (P : Policy) (usdc : Term) (cc : CircleChain) : Prop :=
  ∀ d t tok, cc.linkedToken d t = some tok → P.LinkOK usdc tok

/-- An account of the hub chain: not one of the system's own contracts. -/
def HubChain.Actor (s : HubChain) (a : Term) : Prop :=
  a ≠ s.hub.self ∧ a ≠ s.yield.adapter.self ∧ a ≠ s.yield.vault.self ∧ a ≠ s.gasless.self ∧
  a ≠ s.circle.tokenMessenger ∧ a ≠ s.circle.messageTransmitter ∧ a ≠ s.circle.minter ∧
  s.routers a = none ∧ a ≠ s.yield.aave.spoke

/-- An account of a client chain: not one of the system's own contracts. -/
def ClientChain.Actor (s : ClientChain) (a : Term) : Prop :=
  a ≠ s.client.self ∧ a ≠ s.client.wrapper.self ∧ a ≠ s.circle.tokenMessenger ∧
  a ≠ s.circle.messageTransmitter ∧ a ≠ s.circle.minter ∧ s.routers a = none

/-! ### Hub chain transactions -/

/-- A transaction on the hub chain (model sheet v2.1 §5). -/
inductive HubTxn (C : Crypto) where
  | localShield (caller : Term) (integrator : Option Term) (reqs : List ShieldRequest)
      (legs : List FeeLeg)
  | localTransact (caller : Term) (txs : List (HubTx C)) (decoded : List (Option CommitmentPreimage))
  | atomicUnshield (caller txOrigin : Term) (tx : HubTx C) (d : Domain) (finalRecipient : Term)
      (maxFee : Nat) (uniqueNonce : Term) (rec : BurnRecord)
      (decoded : List (Option CommitmentPreimage))
  | relay (rt : Term) (att : Attestation) (legs : List FeeLeg)
  | directReceive (caller : Term) (att : Attestation) (legs : List FeeLeg)
  | handlerCall (caller : Term) (finalized : Bool) (executed : Nat) (src : Domain) (body : BurnBody)
      (feeExecuted : Nat) (legs : List FeeLeg)
  | lendAndShield (tx : HubTx C) (npk ct : Term) (decoded : List (Option CommitmentPreimage))
      (legs : List FeeLeg)
  | redeemAndShield (tx : HubTx C) (npk ct feeNpk feeCt : Term) (feeAmount : Nat)
      (decoded : List (Option CommitmentPreimage)) (legs : List FeeLeg)
  | vaultDeposit (caller receiver : Term) (assets shares : Nat)
  | vaultRedeem (caller receiver owner : Term) (shares assets : Nat)
  | harvest
  | vaultOwner (caller : Term) (op : VaultOwnerOp)
  | adapterOwner (caller : Term) (op : AdapterOwnerOp)
  | owner (caller : Term) (op : HubOwnerOp)
  | acceptOwnership (caller : Term)
  | gov (op : GovOp)
  | govWindDown
  | syncRevenue
  | triggerWindDown (synced : Bool)
  | signIntent (signer : Term) (i : HubIntent)
  | signPermit (signer : Term) (pm : Permit)
  | submitPermit (pm : Permit)
  | gaslessShield (i : HubIntent) (legs : List FeeLeg)
  | transfer (caller t dst : Term) (amt : Nat)
  | transferFrom (caller t src dst : Term) (amt : Nat)
  | approve (caller t sp : Term) (amt : Nat)
  | foreignBurn (burner txOrigin : Term) (rec : BurnRecord)
  | sendGeneric (sender : Term) (g : GenericMessage)
  | circle (op : CircleOp)
  | ledger (op : LedgerOp)
  | aave (op : AaveOp)

/-- A ledger change the environment may make on the hub chain: never the vault's share token,
    never a rewrite of the hub's USDC. -/
def HubChain.LedgerOpAllowed (s : HubChain) (op : LedgerOp) : Prop :=
  op.Allowed s.hub.usdc ∧ op.token ≠ s.yield.vault.self

/-- One hub transaction's execution under policy `P`, with callback frame `F`, in context
    `ctx`. -/
def HubChain.Exec {C : Crypto} (P : Policy) (s : HubChain) (F : Frame) (ctx : Ctx) :
    HubTxn C → HubChain → Prop
  | .localShield caller integrator reqs legs => fun s' =>
      s.Actor caller ∧ s.LocalShieldBatch F caller integrator reqs legs s'
  | .localTransact caller txs decoded => fun s' =>
      s.Actor caller ∧ s.LocalTransactBatch F caller txs decoded s'
  | .atomicUnshield caller txOrigin tx d finalRecipient maxFee uniqueNonce rec decoded => fun s' =>
      s.Actor caller ∧ s.Actor txOrigin ∧
        s.AtomicUnshield caller txOrigin tx d finalRecipient maxFee uniqueNonce rec decoded s'
  | .relay rt att legs => s.Relay F ctx.iris ctx.now rt att legs
  | .directReceive caller att legs => fun s' =>
      s.Actor caller ∧ s.DirectReceive F ctx.iris ctx.now caller att legs s'
  | .handlerCall caller finalized executed src body feeExecuted legs => fun s' =>
      s.Actor caller ∧ s.HandlerCall F caller finalized executed src body feeExecuted legs s'
  | .lendAndShield tx npk ct decoded legs => s.LendAndShield F tx npk ct decoded legs
  | .redeemAndShield tx npk ct feeNpk feeCt feeAmount decoded legs =>
      s.RedeemAndShield F ctx.now tx npk ct feeNpk feeCt feeAmount decoded legs
  | .vaultDeposit caller receiver assets shares => fun s' =>
      s.Actor caller ∧ s.VaultDeposit F caller receiver assets shares s'
  | .vaultRedeem caller receiver owner shares assets => fun s' =>
      s.Actor caller ∧ s.VaultRedeem F ctx.now caller receiver owner shares assets s'
  | .harvest => s.Harvest F ctx.now
  | .vaultOwner caller op => s.VaultOwnerStep caller op
  | .adapterOwner caller op => s.AdapterOwnerStep caller op
  | .owner caller op => fun s' => op.KeyOK P.keys ∧ op.HookOK P s ∧ s.OwnerStep caller op s'
  | .acceptOwnership caller => s.AcceptOwnership caller
  | .gov op => s.GovStep op
  | .govWindDown => s.GovWindDown
  | .syncRevenue => s.SyncRevenue
  | .triggerWindDown synced => s.TriggerWindDown ctx.now synced
  | .signIntent signer i => fun s' => s.Actor signer ∧ s.SignIntent signer i s'
  | .signPermit signer pm => fun s' => s.Actor signer ∧ s.SignPermit signer pm s'
  | .submitPermit pm => s.SubmitPermit ctx.now pm
  | .gaslessShield i legs => s.GaslessShield F ctx.now i legs
  | .transfer caller t dst amt => fun s' => s.Actor caller ∧ s.TokenTransfer caller t dst amt s'
  | .transferFrom caller t src dst amt => fun s' => s.Actor caller ∧
      ∃ L', s.ledger.transferFrom t caller src dst amt = some L' ∧ s' = { s with ledger := L' }
  | .approve caller t sp amt => fun s' => s.Actor caller ∧ s.TokenApprove caller t sp amt s'
  | .foreignBurn burner txOrigin rec => fun s' => s.Actor burner ∧ s.Actor txOrigin ∧
      ∃ L', s.circle.Burn s.ledger burner txOrigin rec L' ∧
        s' = { s with ledger := L', burns := s.burns ++ [rec] }
  | .sendGeneric sender g => fun s' => s.Actor sender ∧
      s.circle.SendGeneric sender g ∧ s' = { s with generics := s.generics ++ [g] }
  | .circle op => fun s' => op.Allowed P s.hub.usdc ∧ s' = { s with circle := op.apply s.circle }
  | .ledger op => fun s' => s.LedgerOpAllowed op ∧ s' = { s with ledger := op.apply s.ledger }
  | .aave op => fun s' => s' = { s with yield := { s.yield with aave := op.apply s.yield.aave } }

/-- The callback frame of nesting depth at most `n` under policy `P` in context `ctx`. -/
def hubFrame {C : Crypto} (P : Policy) (ctx : Ctx) : Nat → Frame
  | 0 => fun s s' => s' = s
  | n + 1 => Relation.ReflTransGen fun s s' =>
      ∃ tx : HubTxn C, s.Exec P (hubFrame (C := C) P ctx n) ctx tx s'

/-- A hub transaction succeeds: it executes with callback frames of some finite depth. -/
def HubChain.Step {C : Crypto} (P : Policy) (ctx : Ctx) (s : HubChain) (tx : HubTxn C)
    (s' : HubChain) : Prop :=
  ∃ n, s.Exec P (hubFrame (C := C) P ctx n) ctx tx s'

/-! ### Client chain transactions -/

/-- A transaction on a client chain (model sheet v2.1 §5). -/
inductive ClientTxn where
  | shield (caller txOrigin : Term) (note : ShieldData) (maxFee : Nat)
      (finality : Option RequestedFinality) (rec : BurnRecord)
  | shieldWithFee (caller txOrigin : Term) (userNote feeNote : ShieldData) (maxFee : Nat)
      (finality : Option RequestedFinality) (rec : BurnRecord)
  | signIntent (signer : Term) (i : Intent)
  | signPermit (signer : Term) (pm : Permit)
  | submitPermit (pm : Permit)
  | gaslessShield (relayer : Term) (i : Intent) (rec : BurnRecord)
  | relay (rt : Term) (att : Attestation)
  | directReceive (caller : Term) (att : Attestation)
  | handlerCall (caller : Term) (finalized : Bool) (executed : Nat) (src : Domain) (body : BurnBody)
      (feeExecuted : Nat)
  | owner (caller : Term) (op : ClientOwnerOp)
  | acceptOwnership (caller : Term)
  | transfer (caller t dst : Term) (amt : Nat)
  | transferFrom (caller t src dst : Term) (amt : Nat)
  | approve (caller t sp : Term) (amt : Nat)
  | foreignBurn (burner txOrigin : Term) (rec : BurnRecord)
  | sendGeneric (sender : Term) (g : GenericMessage)
  | circle (op : CircleOp)
  | ledger (op : LedgerOp)

/-- One client transaction's execution under policy `P` in context `ctx`. -/
def ClientChain.Step (P : Policy) (ctx : Ctx) (s : ClientChain) : ClientTxn → ClientChain → Prop
  | .shield caller txOrigin note maxFee finality rec => fun s' =>
      s.Actor caller ∧ s.Actor txOrigin ∧ s.Shield caller txOrigin note maxFee finality rec s'
  | .shieldWithFee caller txOrigin userNote feeNote maxFee finality rec => fun s' =>
      s.Actor caller ∧ s.Actor txOrigin ∧
        s.ShieldWithFee caller txOrigin userNote feeNote maxFee finality rec s'
  | .signIntent signer i => fun s' => s.Actor signer ∧ s.SignIntent signer i s'
  | .signPermit signer pm => fun s' => s.Actor signer ∧ s.SignPermit signer pm s'
  | .submitPermit pm => s.SubmitPermit ctx.now pm
  | .gaslessShield relayer i rec => fun s' => s.Actor relayer ∧ s.GaslessShield ctx.now relayer i rec s'
  | .relay rt att => s.Relay ctx.iris ctx.now rt att
  | .directReceive caller att => fun s' => s.Actor caller ∧ s.DirectReceive ctx.iris ctx.now caller att s'
  | .handlerCall caller finalized executed src body feeExecuted => fun s' =>
      s.Actor caller ∧ s.HandlerCall caller finalized executed src body feeExecuted s'
  | .owner caller op => fun s' => op.HookOK P s ∧ s.OwnerStep caller op s'
  | .acceptOwnership caller => s.AcceptOwnership caller
  | .transfer caller t dst amt => fun s' => s.Actor caller ∧ s.TokenTransfer caller t dst amt s'
  | .transferFrom caller t src dst amt => fun s' => s.Actor caller ∧
      ∃ L', s.ledger.transferFrom t caller src dst amt = some L' ∧ s' = { s with ledger := L' }
  | .approve caller t sp amt => fun s' => s.Actor caller ∧ s.TokenApprove caller t sp amt s'
  | .foreignBurn burner txOrigin rec => fun s' => s.Actor burner ∧ s.Actor txOrigin ∧
      ∃ L', s.circle.Burn s.ledger burner txOrigin rec L' ∧
        s' = { s with ledger := L', burns := s.burns ++ [rec] }
  | .sendGeneric sender g => fun s' => s.Actor sender ∧
      s.circle.SendGeneric sender g ∧ s' = { s with generics := s.generics ++ [g] }
  | .circle op => fun s' => op.Allowed P s.client.usdc ∧ s' = { s with circle := op.apply s.circle }
  | .ledger op => fun s' => op.Allowed s.client.usdc ∧ s' = { s with ledger := op.apply s.ledger }

/-! ### The system -/

/-- The whole system: the hub chain's log, each client domain's log (`none` for a domain with
    no client chain), the attestation service and the time. -/
structure System (C : Crypto) where
  hub : Chain HubChain (HubTxn C)
  clients : Domain → Option (Chain ClientChain ClientTxn)
  iris : Iris
  now : Nat

namespace System

variable {C : Crypto}

/-- The context transactions read. -/
def ctx (σ : System C) : Ctx := ⟨σ.iris, σ.now⟩

/-- Replace one client domain's log. -/
def setClient (σ : System C) (d : Domain) (c : Chain ClientChain ClientTxn) : System C :=
  { σ with clients := fun d' => if d' = d then some c else σ.clients d' }

/-- A burn is in its source chain's current state. -/
def BurnCanonical (σ : System C) (b : BurnRecord) : Prop :=
  σ.hub.current.circle.domain = b.source ∧ b ∈ σ.hub.current.burns ∨
  ∃ c, σ.clients b.source = some c ∧ b ∈ c.current.burns

/-- A burn is in its source chain's finalized snapshot. -/
def BurnFinalized (σ : System C) (b : BurnRecord) : Prop :=
  σ.hub.snapshot.circle.domain = b.source ∧ b ∈ σ.hub.snapshot.burns ∨
  ∃ c, σ.clients b.source = some c ∧ b ∈ c.snapshot.burns

/-- A generic message is in its source chain's current state. -/
def GenericCanonical (σ : System C) (g : GenericMessage) : Prop :=
  σ.hub.current.circle.domain = g.source ∧ g ∈ σ.hub.current.generics ∨
  ∃ c, σ.clients g.source = some c ∧ g ∈ c.current.generics

/-- A message is in its source chain's current state. -/
def MsgCanonical (σ : System C) : Message → Prop
  | .burn b => σ.BurnCanonical b
  | .generic g => σ.GenericCanonical g

/-- Circle's fast-transfer fee for a burn's token on its source chain. -/
def fastFee (σ : System C) (b : BurnRecord) : Nat :=
  if σ.hub.current.circle.domain = b.source then σ.hub.current.circle.fastFee b.body.burnToken
  else match σ.clients b.source with
    | some c => c.current.circle.fastFee b.body.burnToken
    | none => 0

/-- One step of the system (model sheet v2.1 §5): a transaction attempted on a chain, a
    finalization or a reorg of a chain, an attestation service step, or the clock. -/
inductive Step (P : Policy) : System C → System C → Prop where
  | hubTx (σ : System C) (tx : HubTxn C) (s' : HubChain)
      (hAttempt : Attempt (HubChain.Step P σ.ctx) σ.hub.current tx s') :
      Step P σ { σ with hub := σ.hub.submit tx s' }
  | clientTx (σ : System C) (d : Domain) (c : Chain ClientChain ClientTxn) (tx : ClientTxn)
      (s' : ClientChain) (hClient : σ.clients d = some c)
      (hAttempt : Attempt (ClientChain.Step P σ.ctx) c.current tx s') :
      Step P σ (σ.setClient d (c.submit tx s'))
  | hubFinalize (σ : System C) (k : Nat) : Step P σ { σ with hub := σ.hub.finalize k }
  | clientFinalize (σ : System C) (d : Domain) (c : Chain ClientChain ClientTxn) (k : Nat)
      (hClient : σ.clients d = some c) : Step P σ (σ.setClient d (c.finalize k))
  | hubReorg (σ : System C) (h' : Chain HubChain (HubTxn C))
      (hReorg : σ.hub.Reorg (HubChain.Step P σ.ctx) h') : Step P σ { σ with hub := h' }
  | clientReorg (σ : System C) (d : Domain) (c c' : Chain ClientChain ClientTxn)
      (hClient : σ.clients d = some c) (hReorg : c.Reorg (ClientChain.Step P σ.ctx) c') :
      Step P σ (σ.setClient d c')
  | attestBurn (σ : System C) (b : BurnRecord) (fast : Bool) (att : Attestation) (iris' : Iris)
      (hAttest : σ.iris.AttestBurn b (σ.BurnCanonical b) (σ.BurnFinalized b) (σ.fastFee b) fast att iris') :
      Step P σ { σ with iris := iris' }
  | attestGeneric (σ : System C) (g : GenericMessage) (att : Attestation) (iris' : Iris)
      (hAttest : σ.iris.AttestGeneric g (σ.GenericCanonical g) att iris') :
      Step P σ { σ with iris := iris' }
  | reattest (σ : System C) (old new : Attestation) (iris' : Iris)
      (hAttest : σ.iris.Reattest old new (σ.MsgCanonical new.msg) iris') :
      Step P σ { σ with iris := iris' }
  | rotate (σ : System C) : Step P σ { σ with iris := σ.iris.rotate }
  | tick (σ : System C) : Step P σ { σ with now := σ.now + 1 }

end System

/-- A hub chain right after deployment: a genesis pool, no events, burns or generic messages,
    no used Circle nonces, re-entrancy guards clear, a fresh vault whose share token has no
    holders, flags or Aave position, the adapter's unlimited USDC approval of the vault
    (ArmadaYieldAdapter.sol:111), wind-down not triggered, and an empty gasless wrapper. Every
    configuration field is free: the deployer's arguments are any the code accepts. -/
def HubChain.Fresh (s : HubChain) : Prop :=
  s.hub.pool = genesis s.hub.pool.feeRatio ∧ s.hub.guardOn = false ∧
  s.events = [] ∧ s.burns = [] ∧ s.generics = [] ∧ s.circle.usedNonces = [] ∧
  s.yield.vault.totalSupply = 0 ∧ s.yield.vault.totalDeposited = 0 ∧ s.yield.vault.totalPaidOut = 0 ∧
  s.yield.vault.cumulativeProtocolFee = 0 ∧ s.yield.vault.accruedProtocolFee = 0 ∧
  s.yield.vault.yieldHighWaterMark = 0 ∧ s.yield.vault.guardOn = false ∧
  s.yield.aave.vaultAssets = 0 ∧
  (∀ h, s.ledger.balance s.yield.vault.self h = 0) ∧ s.ledger.paused s.yield.vault.self = false ∧
  (∀ a, s.ledger.blacklisted s.yield.vault.self a = false) ∧
  s.yield.adapter.guardOn = false ∧
  s.ledger.allowance s.yield.adapter.usdc s.yield.adapter.self s.yield.adapter.vault = 2 ^ 256 - 1 ∧
  s.comps.windDown.triggered = false ∧
  s.gasless.signedIntents = [] ∧ s.gasless.signedPermits = [] ∧ s.gasless.usedPermits = [] ∧
  (∀ u, s.gasless.nonces u = 0)

/-- A client chain right after deployment: no burns or generic messages, no used Circle nonces,
    an empty gasless wrapper. -/
def ClientChain.Fresh (s : ClientChain) : Prop :=
  s.burns = [] ∧ s.generics = [] ∧ s.circle.usedNonces = [] ∧
  s.client.wrapper.signedIntents = [] ∧ s.client.wrapper.signedPermits = [] ∧
  s.client.wrapper.usedPermits = [] ∧ (∀ u, s.client.wrapper.nonces u = 0)

/-- An initial system under policy `P`: every chain freshly deployed with nothing pending, the
    hub's keys and every chain's token links allowed by `P`, every chain wired when `P` says so, each
    client chain at its own domain, none at the hub's, and no attestation issued. -/
def System.Init {C : Crypto} (P : Policy) (σ : System C) : Prop :=
  σ.hub.pending = [] ∧ σ.hub.snapshot.Fresh ∧ σ.hub.snapshot.KeysOK P.keys ∧
  σ.hub.snapshot.circle.LinksOK P σ.hub.snapshot.hub.usdc ∧ (P.wired = true → σ.hub.snapshot.Wired) ∧
  σ.iris.issued = [] ∧
  ∀ d c, σ.clients d = some c →
    c.pending = [] ∧ c.snapshot.Fresh ∧ c.snapshot.circle.LinksOK P c.snapshot.client.usdc ∧
    (P.wired = true → c.snapshot.Wired) ∧ c.snapshot.circle.domain = d ∧
    d ≠ σ.hub.snapshot.circle.domain

/-- The CCTP model's machine under policy `P` (`Machine`, `ArmadaLean/Machine.lean`). -/
def system (C : Crypto) (P : Policy) : Machine (System C) where
  init := System.Init P
  step := System.Step P

end ArmadaLean.Cctp
