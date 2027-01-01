module

public import CoreLean.WilsonLoop.Core.GradientAverage
public import CoreLean.WilsonLoop.Core.GradientMean
import CoreLean.WilsonLoop.Core.StraightLiftPerturbation

/-!
# The gradient of the first average as a transported mean

## Main statements

* `norm_gradMean_sub_one_le` compares the staircase mean near the identity with its value at
  the trivial configuration.
* `exists_norm_Dfw_Qstep_sub_gradMean_le` bounds the error in replacing the difference of
  the first average by the transported mean of fine differences, at a single coarse bond.

## Implementation notes

Both differences use spacing one, so the mean carries a factor of `L = 2h + 1`. We compare
both terms with their values at the trivial configuration in the same local gauge. Using
one staircase per sample in place of the paths of the source costs a term proportional
to the bound on the fine differences in the estimate of the error.

## References

* Supplement `lem:regular-averages` (ii), `eq:translated-transports`.
* Core `lem:axial-box`, `lem:covariance` (ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean.MultiscaleAverages

open Finset LatticePaths Blocks BlockPaths RelativeAverage WilsonLoop BlockHolonomies

variable {N h m k j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => nn h m k j
local notation "Coarse" => nn h m k (j + 1)
local notation "L" => (2 * h + 1 : ℕ)

/-- In the comparison of Supplement `lem:regular-averages` (ii), removing the staircase
transports costs at most `8 L a K` and removing the fine bond transport costs at most
`4 a M`. Only the bonds in the staircase box need be unitary. -/
theorem norm_gradMean_sub_one_le [NeZero N] {W : Config N Fine} {B : Form1 N Fine}
    {μ ν : Fin 4} {y : Site Coarse} {a M K : ℝ} (ha : a ≤ 1 / 2)
    (hW : ∀ ρ z, ‖(W ρ z : Mat) - 1‖ ≤ a) (hB : ∀ ρ z, ‖B ρ z‖ ≤ M)
    (hU : ∀ ρ z, z ∈ siteBox (up h m k j y) (5 * h) →
      z + unit _ ρ ∈ siteBox (up h m k j y) (5 * h) → IsU (W ρ z))
    (hK : ∀ z, dinf z (up h m k j y) ≤ 5 * h → ‖Dfw 1 W μ (B ν) z‖ ≤ K) :
    ‖gradMean 1 W B μ ν y - gradMean 1 1 B μ ν y‖ ≤
      2 * ((4 * L : ℕ) * a) * K + 4 * a * M := by
  classical
  have ha₀ := (norm_nonneg _).trans (hW 0 0)
  -- Extend just the unitary bonds for the global path estimate.
  let W₀ : Config N Fine := fun ρ z ↦ if IsU (W ρ z) then W ρ z else 1
  have hu₀ : W₀.IsGaugeField := by
    intro ρ z
    dsimp only [W₀]
    split_ifs with hu
    · exact hu
    · exact IsU.one
  have hw₀ (ρ z) : ‖(W₀ ρ z : Mat) - 1‖ ≤ a := by
    dsimp only [W₀]
    split_ifs
    · exact hW ρ z
    · simpa using ha₀
  have he : EqOnBondsIn (siteBox (up h m k j y) (5 * h)) W W₀ := by
    rintro ⟨ρ, z⟩ hz
    obtain ⟨hz₀, hz₁⟩ := mem_bondsIn.mp hz
    exact (ite_eq_left (hU ρ z hz₀ hz₁)).symm
  unfold gradMean
  rw [← smul_sub, ← sum_sub_distrib]
  refine norm_inv_smul_sum_le (by rw [card_gradSamples]; positivity) rfl fun s hs ↦ ?_
  let v := gradOffset (ν := ν) (κ := μ) s
  let z := ofs (up h m k j y) v
  let γ := stair (up h m k j y) v [0, 1, 2, 3] 0
  obtain ⟨hl, hd⟩ := gradOffset_bounds (ν := ν) (κ := μ) hs
  have hz : dinf z (up h m k j y) ≤ 5 * h := by
    refine GridMaps.dinf_ofs_self_le _ fun σ ↦ ?_
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hd σ
  have hlen : γ.length ≤ 4 * L := by
    rw [Fin.sum_univ_four] at hl
    simpa only [γ, v, length_stair, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, add_assoc] using hl
  have hh := Config.hol_congr he (γ := γ) fun _ hb ↦ gradSample_stair_mem _ hs hb
  have ht := norm_Ad_hol_sub_le hu₀ (V' := 1) (fun _ _ ↦ IsU.one) hw₀ γ (Dfw 1 W μ (B ν) z)
  rw [← hh, Config.hol_one, Ad_one] at ht
  rw [Config.hol_one, Ad_one]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Dfw 1 W μ (B ν) z) _).trans
    (add_le_add (ht.trans ?_) (norm_Dfw_one_sub_le ha (hW μ z) (hB ν _)))
  gcongr
  exact hK z hz

/-- **The gradient of the first average at a coarse bond**, Supplement
`lem:regular-averages` (ii). At spacing one it is `L` times the staircase mean up to
`C ω (M + K)`, for small plaquettes on the cube of half-width `6L`. Here `M` bounds the form
and `K` its fine forward differences in the given component on that cube. The staircase
version of the mean gives an extra `K` term compared with the source's error. -/
theorem exists_norm_Dfw_Qstep_sub_gradMean_le [NeZero N] (G : GaugeGroup N)
    (hG : IsClosed G.mats) (h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k →
      2 * (6 * ((2 * h + 1 : ℕ) : ℤ)) + 2 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)} {A : Form1 N (nn h m k j)} {y : Site (nn h m k (j + 1))}
        {ω M K : ℝ},
      (∀ ρ z, z ∈ boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
          (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ)) →
        z + unit _ ρ ∈ boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
          (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ)) → V ρ z ∈ G.carrier ∧ ‖A ρ z‖ ≤ M) →
      0 ≤ ω → ω ≤ c → 0 ≤ M →
      PlaqBoundHS V (boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
        (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ))) ω →
      ∀ {V' : Config N (nn h m k (j + 1))} {μ ν : Fin 4}, V' μ y = avgM V (up h m k j y) μ h →
      (∀ z, PlaqIn (boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
          (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ))) μ ν z → ‖Dfw 1 V μ (A ν) z‖ ≤ K) →
      ‖Dfw 1 V' μ (Qstep h m k j V A ν) y - ((2 * h + 1 : ℕ) : ℂ) • gradMean 1 V A μ ν y‖ ≤
        C * ω * (M + K) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hD⟩ := exists_norm_Dfw_Qstep_sub_le N h
  obtain ⟨K₀, hK₀, hcube⟩ := exists_isAverageGauge_cube G hG h
  obtain ⟨c, hc, hcube⟩ := hcube (lt_min hc₁ one_half_pos)
  let ℓ := 2 * h + 1
  refine ⟨c, (C₁ + ℓ * (2 * (4 * ℓ : ℕ) + 4)) * K₀, hc, by positivity, ?_⟩
  intro m k j hj hn V A y ω M K hVA hω hωc hM hPl V' μ ν hV' hK
  obtain ⟨ha, u, W, B, hg⟩ := hcube hj hn hVA hω hωc hM hPl
  let W' : Config N (nn h m k (j + 1)) := fun ρ x ↦ avgM W (up h m k j x) ρ h
  -- The regional gauge acts by the same conjugation on both terms.
  have hbox (z) (hz : dinf z (up h m k j y) ≤ 5 * h + 2) :
      z ∈ boxR (up h m k j y) (fun _ ↦ -(6 * (ℓ : ℤ))) (fun _ ↦ 6 * (ℓ : ℤ)) :=
    mem_boxR_of_dinf_le (by omega)
  have hQ := hg.Dfw_Qstep_eq (ν := ν) (W' := W') hj hV' rfl
  have hGm := gradMean_gauge_of_eqOnBondsOf (y := y) (κ := μ) (ν := ν) (A := A)
    1 u hg.gauge_eq hg.form_eq fun z hz ↦
      ⟨hbox z (by omega), hbox _ ((dinf_triangle _ z _).trans
        ((Nat.add_le_add (dinf_add_unit z ν) hz).trans (by omega)))⟩
  rw [← SupportCont.opNorm_Ad_unitary (hg.unitary (up h m k j y)), Ad_sub, Ad_smul, ← hQ, ← hGm]
  -- Compare both terms with the same difference at the trivial configuration.
  have hnear := hD (by omega) (mul_nonneg hK₀ hω) (ha.trans (min_le_left _ _)) hM
    hg.norm_sub_one_le hg.norm_form_le (W' := W') (μ := μ) (ν := ν) (y := y) rfl
  have hmean := norm_gradMean_sub_one_le (μ := μ) (ν := ν) (y := y) (K := K)
    (ha.trans (min_le_right _ _)) hg.norm_sub_one_le hg.norm_form_le (by
      intro ρ z hz hz'
      have h₀ := hbox z ((mem_siteBox.mp hz).trans (by omega))
      have h₁ := hbox _ ((mem_siteBox.mp hz').trans (by omega))
      rw [← hg.gauge_eq ρ z ⟨h₀, h₁⟩, Config.gauge]
      exact (IsU.mul (hg.unitary _) (G.unitary _ (hVA ρ z h₀ h₁).1)).mul
        (IsU.inv (hg.unitary _))) (by
      intro z hz
      have hp := plaqIn_boxR_of_dinf_le hz μ ν
      rw [hg.norm_Dfw_eq hp]
      exact hK z hp)
  have hflat : Dfw 1 1 μ (Qstep h m k j 1 B ν) y = (ℓ : ℂ) • gradMean 1 1 B μ ν y := by
    rw [← Dfw_Qstep_one_eq_gradMean hj, mul_one, WalkLocal.Dfw_one_eq
      (show (ℓ : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero (2 * h))]
  rw [hflat] at hnear
  have hK₁ : 0 ≤ K := (norm_nonneg _).trans (hK _ (plaqIn_boxR_of_dinf_le
    (by rw [dinf_self]; exact Nat.zero_le _) μ ν))
  calc
    _ ≤ C₁ * (K₀ * ω) * M + ℓ * (2 * ((4 * ℓ : ℕ) * (K₀ * ω)) * K + 4 * (K₀ * ω) * M) := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ ((ℓ : ℂ) • gradMean 1 1 B μ ν y) _).trans
        (add_le_add hnear ?_)
      rw [← smul_sub, norm_smul, Complex.norm_natCast, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left hmean (by positivity)
    _ ≤ C₁ * (K₀ * ω) * (M + K) +
        ℓ * (2 * ((4 * ℓ : ℕ) * (K₀ * ω)) * (M + K) + 4 * (K₀ * ω) * (M + K)) := by
      gcongr <;> first | exact le_add_of_nonneg_right hK₁ | exact le_add_of_nonneg_left hM
    _ = _ := by ring

end CoreLean.MultiscaleAverages
