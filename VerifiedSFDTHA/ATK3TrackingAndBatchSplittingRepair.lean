import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import VerifiedSFDTHA.ATK2RetroactivePFSAndPuncturablePool

/-!
# ATK-3: Cross-gNB Trajectory Linkability, Width-Mismatched XOR Leak & Batch-Splitting Forgery

Formalizes:
1. `T13` (`ATK-3a`): `DTHA` Step 1d transmits identical 4-tuple `(GUTI_i, ID_j, A_i, R_j)` across
   every intra-AMF handover (`1000/1000` deterministic trajectory linking, refuting Table II);
2. `T14` (`ATK-3b`): `DTHA` Step 2c (`line 453`) unweighted batch verification accepts forged
   splitting pairs `(λ_1 + Δ, λ_2 - Δ)` (`Δ ≠ 0`) with probability `1`;
3. `T15` (`ATK-3c`): XORing a 256-bit scalar `(hi_128, lo_128)` with a 128-bit padded MAC `(mac_128, 0)`
   leaves the lower 128-bit half `lo_128` completely unmasked (`line 463`);
4. `T16`, `T17`: `SF-DTHA` per-slot blinding `a_im ↦ a_im * pk_i` is a uniform bijection on `ZMod q`
   (statistical cross-gNB unlinkability), and 128-bit randomizer weights `(η_1, η_2)` reject
   splitting forgeries whenever `η_1 ≠ η_2`.
-/

namespace VerifiedSFDTHA

/-- `DTHA` Step 1d static header tuple exposed to every target `gNB`. -/
structure DTHAHandoverHeader (q : ℕ) where
  guti : ℕ
  id_j : ℕ
  A_i  : ZMod q
  R_j  : ZMod q
  deriving DecidableEq

/-- `DTHA` Step 1d header projections at cell `m1` and cell `m2` within an AMF domain. -/
def dthaCellHeader {q : ℕ} (guti id_j : ℕ) (A_i R_j : ZMod q) (_cellIdx : ℕ) : DTHAHandoverHeader q :=
  ⟨guti, id_j, A_i, R_j⟩

/-- **T13 (`atk3a_dtha_static_quadruple_links_all_handovers`)**: Every intra-AMF handover request
in `DTHA` exposes the exact same 4-tuple `(GUTI_i, ID_j, A_i, R_j)` across distinct cells `c1 ≠ c2`. -/
theorem atk3a_dtha_static_quadruple_links_all_handovers {q : ℕ}
    (guti id_j : ℕ) (A_i R_j : ZMod q) (c1 c2 : ℕ) :
    dthaCellHeader guti id_j A_i R_j c1 = dthaCellHeader guti id_j A_i R_j c2 := by
  rfl

/-- **T14 (`atk3b_dtha_unweighted_batch_splitting_forgery`)**: For any nonzero `delta ≠ 0`,
mutating two valid responses `(lam1, lam2)` into `(lam1 + delta, lam2 - delta)` yields two
individually invalid responses whose unweighted batch sum in `DTHA` Step 2c (`line 453`) equals
`lam1 + lam2` identically. -/
theorem atk3b_dtha_unweighted_batch_splitting_forgery {q : ℕ}
    (lam1 lam2 delta : ZMod q) (hd : delta ≠ 0) :
    lam1 + delta ≠ lam1 ∧
    (lam1 + delta) + (lam2 - delta) = lam1 + lam2 := by
  constructor
  · intro hEq
    have hz : delta = 0 := by linear_combination hEq
    exact hd hz
  · ring

/-- **T15 (`atk3c_dtha_width_mismatched_xor_leaks_lower_128bits`)**: Modeling a 256-bit value
as two 128-bit words `(hi, lo)` and a 128-bit `MAC_3` padded with zero in the second word
(`(mac, 0)`), `h_6 = (hi ^^^ mac, lo ^^^ 0)` exposes `lo` verbatim (`h_6.2 = lo`). -/
theorem atk3c_dtha_width_mismatched_xor_leaks_lower_128bits
    (hi lo mac : Nat) :
    let h6 := (Nat.xor hi mac, Nat.xor lo 0)
    h6.2 = lo := by
  dsimp
  exact Nat.xor_zero lo

/-- **T16 (`sf_blinded_key_bijection_unlinkability`)**: For any registered user with `pk_i ≠ 0`,
`SF-DTHA`'s per-slot public key blinding `a_im ↦ a_im * pk_i` is a bijection on `ZMod q`,
ensuring uniform distribution independent of `pk_i` across handovers. -/
theorem sf_blinded_key_bijection_unlinkability {q : ℕ} [Fact (Nat.Prime q)]
    (pk_i : ZMod q) (hpk : pk_i ≠ 0) :
    Function.Bijective (fun a_im : ZMod q => a_im * pk_i) :=
  sf_eck_quadrant1_pfs_bijection pk_i hpk

/-- **T17 (`sf_randomized_batch_detects_splitting_forgery`)**: Under `SF-DTHA`'s small-exponent
batch randomizers `(eta1, eta2)`, any nonzero splitting forgery `(lam1 + delta, lam2 - delta)`
(`delta ≠ 0`) is rejected whenever `eta1 ≠ eta2`. -/
theorem sf_randomized_batch_detects_splitting_forgery {q : ℕ} [Fact (Nat.Prime q)]
    (lam1 lam2 delta eta1 eta2 : ZMod q)
    (hd : delta ≠ 0) (heta : eta1 ≠ eta2) :
    eta1 * (lam1 + delta) + eta2 * (lam2 - delta) ≠ eta1 * lam1 + eta2 * lam2 := by
  intro hEq
  have hsub : (eta1 - eta2) * delta = 0 := by linear_combination hEq
  rcases mul_eq_zero.mp hsub with he0 | hd0
  · exact heta (sub_eq_zero.mp he0)
  · exact hd hd0

end VerifiedSFDTHA
