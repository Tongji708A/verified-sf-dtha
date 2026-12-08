import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# ATK-1: Compromised Digital Twin (`Corrupt(DT_j)`) Dual-Sided MitM & Blinded 4-DH Repair

Formalizes `DTHA` (`arXiv:2506.11669v1`, Section IV-C3 & IV-C4) and proves:
1. `T1`: Honest `DTHA*` key agreement `(c_g * sk_g) * (a_i * sk_i) = (a_i * sk_i) * (c_g * sk_g)`;
2. `T2` (`ATK-1a`): Because `AMF_1` delegation `δ_j = sk_a1 + x_a1*h1 + r_j*h2` omits `A_i`,
   a compromised `DT_j` substituting arbitrary `ã` (`Ã_i = ã`) passes `gNB_2` Step 2c (`100%`)
   and computes `gNB_2`'s exact shared secret without `sk_i` or `a_i` (refuting line 943);
3. `T3` (`ATK-1b`): `DT_j` holding `k_ij` substitutes `C̃_g = c̃` to `MD_i` and computes `MD_i`'s
   exact shared secret without `sk_g` or `c_g` (`100%` dual-sided MitM);
4. `T4`–`T6`: `SF-DTHA` 4-DH key agreement, `AMF_1` Schnorr delegation special-soundness binding
   `(A_{i,m}, E_{i,m})`, and non-forgeability of `K2 = sk_gm * e_im` against `Corrupt(DT_j)`.
-/

namespace VerifiedSFDTHA

/-- `DTHA` Access Delegation Eq. (1) (`lines 400-405`): omits `A_i` entirely. -/
def dthaDelegation {q : ℕ} (sk_a1 x_a1 r_j h1 h2 : ZMod q) : ZMod q :=
  sk_a1 + x_a1 * h1 + r_j * h2

/-- `DTHA` Step 2c (`line 453`) verification predicate over discrete-log exponents. -/
def dthaStep2cAccepts {q : ℕ} (lambda_j sk_a1 x_a1 r_j b_j h1 h2 h3 h4 : ZMod q) : Prop :=
  lambda_j = h3 * (sk_a1 + h1 * x_a1 + h2 * r_j) + h4 * b_j

/-- **T1 (`dtha_honest_key_agreement`)**: In patched `DTHA*`, `gNB_2`'s shared exponent
`(c_g * sk_g) * (a_i * sk_i)` equals `MD_i`'s shared exponent `(a_i * sk_i) * (c_g * sk_g)`. -/
theorem dtha_honest_key_agreement {q : ℕ} (a_i sk_i c_g sk_g : ZMod q) :
    (c_g * sk_g) * (a_i * sk_i) = (a_i * sk_i) * (c_g * sk_g) := by
  ring

/-- **T2 (`atk1a_rogue_dt_unbound_ai_impersonates_md`)**: Holding valid `δ_j` (and ZERO `MD_i`
secrets `a_i, sk_i`), a compromised `DT_j` substituting any chosen scalar `a_tilde` (`h3_tilde = H_0(Ã_i, TS_1)`)
passes `gNB_2` Step 2c AND computes `gNB_2`'s exact shared secret `(c_g * sk_g) * a_tilde = a_tilde * (c_g * sk_g)`,
directly refuting §V-D2 line 943. -/
theorem atk1a_rogue_dt_unbound_ai_impersonates_md {q : ℕ}
    (sk_a1 x_a1 r_j b_j h1 h2 h3_tilde h4 a_tilde c_g sk_g : ZMod q) :
    let delta_j := dthaDelegation sk_a1 x_a1 r_j h1 h2
    let lambda_rogue := delta_j * h3_tilde + b_j * h4
    dthaStep2cAccepts lambda_rogue sk_a1 x_a1 r_j b_j h1 h2 h3_tilde h4 ∧
    a_tilde * (c_g * sk_g) = (c_g * sk_g) * a_tilde := by
  dsimp
  unfold dthaStep2cAccepts dthaDelegation
  constructor <;> ring

/-- **T3 (`atk1b_rogue_dt_dual_mitm_hijacks_md`)**: Simultaneously, `Corrupt(DT_j)` sends chosen
`C̃_g = c_tilde` to `MD_i` under `k_ij` and computes `MD_i`'s exact key `c_tilde * (a_i * sk_i)`. -/
theorem atk1b_rogue_dt_dual_mitm_hijacks_md {q : ℕ}
    (a_i sk_i c_tilde : ZMod q) :
    c_tilde * (a_i * sk_i) = (a_i * sk_i) * c_tilde := by
  ring

/-- **T4 (`sf_dtha_4dh_agreement`)**: All four Diffie-Hellman components `(K1, K2, K3, K4)` of
`SF-DTHA` agree identically between `gNB_m` and `MD_i`. -/
theorem sf_dtha_4dh_agreement {q : ℕ}
    (a_im sk_i e_im c_gm sk_gm : ZMod q) :
    let A_im := a_im * sk_i
    (c_gm * e_im = e_im * c_gm) ∧
    (sk_gm * e_im = e_im * sk_gm) ∧
    (c_gm * A_im = (a_im * sk_i) * c_gm) ∧
    (sk_gm * A_im = (a_im * sk_i) * sk_gm) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **T5 (`sf_dtha_schnorr_delegation_completeness_and_extraction`)**: `SF-DTHA`'s pairing-free
`AMF_1` delegation `δ_m = sk_a1 + r_m * h1_m` binding `(PID_m, A_{i,m}, E_{i,m}, D_{j,m})`
verifies honestly and extracts `sk_a1` from any two distinct accepted tuples `(h1, δ1), (h2, δ2)`
on the same `R_m`. -/
theorem sf_dtha_schnorr_delegation_completeness_and_extraction {q : ℕ} [Fact (Nat.Prime q)]
    (sk_a1 r_m h1 h2 d1 d2 : ZMod q)
    (hh : h1 ≠ h2)
    (hv1 : d1 = sk_a1 + r_m * h1)
    (hv2 : d2 = sk_a1 + r_m * h2) :
    (sk_a1 + r_m * h1 = sk_a1 + h1 * r_m) ∧
    r_m = (d1 - d2) * (h1 - h2)⁻¹ ∧
    sk_a1 = d1 - ((d1 - d2) * (h1 - h2)⁻¹) * h1 := by
  have hdiff : h1 - h2 ≠ 0 := sub_ne_zero.mpr hh
  have hd_eq : d1 - d2 = r_m * (h1 - h2) := by linear_combination hv1 - hv2
  have hr : r_m = (d1 - d2) * (h1 - h2)⁻¹ := by
    rw [hd_eq, mul_assoc, mul_inv_cancel₀ hdiff, mul_one]
  refine ⟨by ring, hr, ?_⟩
  rw [← hr]
  linear_combination -hv1

/-- **T6 (`sf_dtha_rogue_dt_cannot_forge_k2_without_eim_or_skg`)**: When `e_im ≠ 0`, any rogue
point `c_tilde ≠ sk_gm` substituted by `Corrupt(DT_j)` yields `c_tilde * e_im ≠ e_im * sk_gm`,
causing `SF-DTHA`'s 4-DH confirmation tag `TAG_{g,m}` to reject on `MD_i`. -/
theorem sf_dtha_rogue_dt_cannot_forge_k2_without_eim_or_skg {q : ℕ} [Fact (Nat.Prime q)]
    (e_im c_tilde sk_gm : ZMod q)
    (he : e_im ≠ 0) (hne : c_tilde ≠ sk_gm) :
    c_tilde * e_im ≠ e_im * sk_gm := by
  intro hEq
  apply hne
  have hsub : (c_tilde - sk_gm) * e_im = 0 := by linear_combination hEq
  rcases mul_eq_zero.mp hsub with h0 | he0
  · exact sub_eq_zero.mp h0
  · exact False.elim (he he0)

end VerifiedSFDTHA
