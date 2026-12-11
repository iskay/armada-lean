-- ABOUTME: Source authentication for the CCTP model: who can cause a credit on the hub or a payout on a client.
-- ABOUTME: On the honest machine every inbound credit and every payout comes from a genuine burn by a registered pool.
/-
  ArmadaLean.Cctp.Authentication — statement batch 3, source authentication (S6, S6c).

  Design record: model sheet v2.1 §6 stage C and §15; statement batch 3, approved by Butters
  2026-12-11 (`.context/phase3/batch3-statements.md`). Authentication is relative to the
  registered counterpart (the hub's `remotePools`, the client's `hubPool`), which the owner may
  set: the owner's registry is trusted, its wiring of Circle's contracts is the `wired` policy
  (`HubChain.Wired`, `ClientChain.Wired`).
-/
import ArmadaLean.Cctp.Invariants
import ArmadaLean.Types.Reachable

namespace ArmadaLean.Cctp

/-- **Inbound credits are authenticated.** On the honest machine, with sound proofs, in every
    reachable state: a relay leaves the hub's pool unchanged, or it delivers a burn Circle
    attested whose sender is the remote pool the hub registered for its source domain (the
    handler's caller and sender checks, PrivacyPool.sol:199-292; the router's envelope check,
    CCTPHookRouter.sol:62-65; MessageTransmitterV2.sol:286-313); a direct `receiveMessage` never
    changes the pool; and no external caller can run the shield handler. -/
theorem inbound_credit_authenticated (C : SoundCrypto) (σ : ReachableState (system C.crypto honest)) :
    let s := σ.state.hub.current
    (∀ (F : Frame) (rt : Term) (att : Attestation) (legs : List FeeLeg) (s' : HubChain),
      s.Relay F σ.state.iris σ.state.now rt att legs s' →
      s'.hub.pool = s.hub.pool ∨
        ∃ b, att.msg = .burn b ∧ att ∈ σ.state.iris.issued ∧
          b.body.messageSender = s.hub.remotePools b.source) ∧
    (∀ (F : Frame) (caller : Term) (att : Attestation) (legs : List FeeLeg) (s' : HubChain),
      s.DirectReceive F σ.state.iris σ.state.now caller att legs s' → s'.hub.pool = s.hub.pool) ∧
    (∀ (F : Frame) (caller : Term) (fin : Bool) (ex : Nat) (src : Domain) (body : BurnBody) (fe : Nat)
      (legs : List FeeLeg) (s' : HubChain), ¬ s.HandlerCall F caller fin ex src body fe legs s') := by
  sorry

/-- **Payouts are authenticated.** On the honest machine, on every client chain, in every
    reachable state: a relay carries a message whose mint recipient is not the client (so the
    unshield handler does not run), or it delivers a burn Circle attested from the client's hub
    domain whose sender is the registered hub pool (PrivacyPoolClient.sol:245-331); a direct
    `receiveMessage` never lowers the client's own USDC; and no external caller can run the
    unshield handler. -/
theorem payout_authenticated (C : SoundCrypto) (σ : ReachableState (system C.crypto honest)) :
    ∀ d c, σ.state.clients d = some c →
    let s := c.current
    (∀ (rt : Term) (att : Attestation) (s' : ClientChain),
      s.Relay σ.state.iris σ.state.now rt att s' →
      (∃ body, att.msg.hookBody = some body ∧ body.mintRecipient.toAddress ≠ s.client.self) ∨
        ∃ b, att.msg = .burn b ∧ att ∈ σ.state.iris.issued ∧ b.source = s.client.hubDomain ∧
          b.body.messageSender = s.client.hubPool) ∧
    (∀ (caller : Term) (att : Attestation) (s' : ClientChain),
      s.DirectReceive σ.state.iris σ.state.now caller att s' →
      s.ledger.balance s.client.usdc s.client.self ≤ s'.ledger.balance s.client.usdc s.client.self) ∧
    (∀ (caller : Term) (fin : Bool) (ex : Nat) (src : Domain) (body : BurnBody) (fe : Nat)
      (s' : ClientChain), ¬ s.HandlerCall caller fin ex src body fe s') := by
  sorry

end ArmadaLean.Cctp
