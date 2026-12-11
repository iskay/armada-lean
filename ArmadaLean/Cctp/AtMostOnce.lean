-- ABOUTME: At-most-once receipt for the CCTP model: one nonce per attested message, and no nonce used twice on a chain.
-- ABOUTME: Together, each message is received at most once on the current history of each chain, under every policy.
/-
  ArmadaLean.Cctp.AtMostOnce — statement batch 3, at most once (S7a, S7b).

  Design record: model sheet v2.1 §5.2 (RM4), §5.6 (assumption T-2b) and §15; statement batch 3,
  approved by Butters 2026-12-11 (`.context/phase3/batch3-statements.md`). Receiving a message is
  the only step that uses a nonce (`CircleChain.Receive`, `CircleChain.useNonce`), so a chain's
  used nonces are its receipts; a reorg drops a receipt together with its effects.
-/
import ArmadaLean.Cctp.System
import ArmadaLean.Types.Reachable

namespace ArmadaLean.Cctp

/-- **One nonce per message.** In every reachable state, under every policy, two attestations
    Circle issued carry the same message exactly when they carry the same nonce (Circle's
    assumption T-2b, carried through every attestation and re-attestation;
    MessageTransmitterV2.sol:286-313 keys receipt on the nonce). -/
theorem one_nonce_per_message {C : Crypto} {P : Policy} (σ : ReachableState (system C P)) :
    ∀ a ∈ σ.state.iris.issued, ∀ a' ∈ σ.state.iris.issued, a.msg = a'.msg ↔ a.nonce = a'.nonce := by
  sorry

/-- **Receipts once.** In every reachable state, under every policy, no chain's current state
    has used a Circle nonce twice (MessageTransmitterV2.sol:286-313, RM4). -/
theorem receipts_once {C : Crypto} {P : Policy} (σ : ReachableState (system C P)) :
    σ.state.hub.current.circle.usedNonces.Nodup ∧
      ∀ d c, σ.state.clients d = some c → c.current.circle.usedNonces.Nodup := by
  sorry

end ArmadaLean.Cctp
