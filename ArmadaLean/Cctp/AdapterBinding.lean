-- ABOUTME: The yield adapter's binding: what a lend or redeem proof's public inputs pin down.
-- ABOUTME: A relayer cannot redirect an adapter lend or redeem, swap its ciphertexts, or raise the bound fee.
/-
  ArmadaLean.Cctp.AdapterBinding — statement batch 3, adapter binding (S9).

  Design record: model sheet v2.1 §5.4 and §15; statement batch 3, approved by Butters
  2026-12-11 (`.context/phase3/batch3-statements.md`). As with the atomic binding
  (`ArmadaLean.Cctp.Binding`), both statements are about the adapter's step relations
  themselves, so they hold in every hub state and under every verification key.
-/
import ArmadaLean.Cctp.HubYield

namespace ArmadaLean.Cctp

/-- An adapter lend the hub accepted: the step with every argument, and the evidence that its
    checks pass. -/
structure AcceptedLend (C : Crypto) where
  s : HubChain
  s' : HubChain
  F : Frame
  tx : HubTx C
  npk : Term
  ct : Term
  decoded : List (Option CommitmentPreimage)
  legs : List FeeLeg
  accepted : s.LendAndShield F tx npk ct decoded legs s'

/-- An adapter redeem the hub accepted at time `now`: the step with every argument, and the
    evidence that its checks pass. -/
structure AcceptedRedeem (C : Crypto) where
  s : HubChain
  s' : HubChain
  F : Frame
  now : Nat
  tx : HubTx C
  npk : Term
  ct : Term
  feeNpk : Term
  feeCt : Term
  feeAmount : Nat
  decoded : List (Option CommitmentPreimage)
  legs : List FeeLeg
  accepted : s.RedeemAndShield F now tx npk ct feeNpk feeCt feeAmount decoded legs s'

/-- **Lend binding.** Two accepted adapter lends whose proofs carry the same bound-parameters
    hash shield the shares to the same note key with the same ciphertext
    (ArmadaYieldAdapter.sol:181-254; `YieldAdaptParams.encode`). -/
theorem lend_binding {C : Crypto} (a₁ a₂ : AcceptedLend C)
    (hSame : a₁.tx.pub.boundParamsHash = a₂.tx.pub.boundParamsHash) :
    a₁.npk = a₂.npk ∧ a₁.ct = a₂.ct := by
  sorry

/-- **Redeem binding.** Two accepted adapter redeems whose proofs carry the same
    bound-parameters hash agree on the user's note key and ciphertext, the fee note's key and
    ciphertext, and the fee amount (ArmadaYieldAdapter.sol:267-377). -/
theorem redeem_binding {C : Crypto} (a₁ a₂ : AcceptedRedeem C)
    (hSame : a₁.tx.pub.boundParamsHash = a₂.tx.pub.boundParamsHash) :
    a₁.npk = a₂.npk ∧ a₁.ct = a₂.ct ∧ a₁.feeNpk = a₂.feeNpk ∧ a₁.feeCt = a₂.feeCt ∧
      a₁.feeAmount = a₂.feeAmount := by
  sorry

end ArmadaLean.Cctp
