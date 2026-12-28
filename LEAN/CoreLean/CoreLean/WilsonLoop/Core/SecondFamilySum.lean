module

public import CoreLean.WilsonLoop.Core.AdmissibleDepth
public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.FinerBackground
public import CoreLean.WilsonLoop.Core.FinerSmoothAction
public import CoreLean.WilsonLoop.Core.FinerSumCube
public import CoreLean.WilsonLoop.Core.LowerCells
public import CoreLean.WilsonLoop.Core.RegularValueCells
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Comparison
public import Mathlib.Analysis.PSeries

/-!
# The second family in the lower-scale chain estimate

## Main statements

* `ParameterSystem.IsAdmissible.sum_ref_rpow_le` sums any power above two.
* `Label.SecondFamilyBound.sum_cube_le` sums the terms and counterterms in one layer cube.
* `exists_secondFamily_sum_le` chooses the constant before the system and label.

## Implementation notes

Sum the domains at a fixed base point first. Every domain contains its fine cube, so
`eq:domain-sum` applies there. Counting the points in a coarse cube then costs exactly
`M⁴ L^(4(i-j))` for both sums. This avoids counting all the base points of a domain.

## References

Core `def:admissible`(v), the remark after `lem:finer-sum`, `def:lower-cells` and
`prop:lower-scale-chain` ("The second family").
-/

@[expose] public section

open Finset Real

noncomputable section

namespace CoreLean.WilsonLoop

namespace ParameterSystem.IsAdmissible

variable {a : AdmissibleConstants} {P : ParameterSystem} {ĝ : ℕ → ℝ} {n : ℕ}

/-- Core `def:admissible`(v). Below order `n`, comparison with the p-series starts at
distance one and the bound depends only on `c_g` and the exponent. -/
theorem sum_ref_rpow_le (h : P.IsAdmissible a ĝ) (hn : n ≤ P.k) {p : ℝ} (hp : 2 < p) :
    ∑ j : Fin n, ĝ j ^ p ≤ ∑' m : ℕ, (a.cg * m) ^ (-p / 2) := by
  have hc := a.cg_pos
  have hs : Summable fun m : ℕ ↦ (a.cg * m) ^ (-p / 2) := by
    simpa only [Real.mul_rpow hc.le (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow.mpr (show -p / 2 < -1 by linarith)).mul_left (a.cg ^ (-p / 2))
  refine sum_le_tsum_of_le_comp (fun j : Fin n ↦ n - j.val)
    (fun m ↦ Real.rpow_nonneg (by positivity) _) (fun j ↦ ?_)
    (fun j _ j' _ he ↦ Fin.ext (by dsimp at he; omega)) hs univ
  have hj := h.ref_pos (j.isLt.le.trans hn)
  have he : ĝ j ^ p = (ĝ j ^ (-2 : ℤ)) ^ (-p / 2) := by
    rw [← Real.rpow_neg_ofNat, ← Real.rpow_mul hj.le]
    congr 1
    ring
  rw [he, Nat.cast_sub j.isLt.le]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hc (sub_pos.2 (by exact_mod_cast j.isLt)))
    ((le_add_of_nonneg_left (zpow_pos (h.ref_pos hn) _).le).trans
      (h.ref_zpow_add_le j.isLt.le hn)) (by linarith)

/-- Core `prop:lower-scale-chain`. Paying for the radius changes the exponent from
`κ₀ - 4` to `κ₀ - 6` in the sum of `ĝ_j⁻² Eᶜ_j`. -/
theorem sum_secondFamily_eq (h : P.IsAdmissible a ĝ) (hn : n ≤ P.k) (E₀ κ₀ : ℝ) :
    ∑ j : Fin n, ĝ j ^ (-2 : ℤ) * (E₀ * ĝ j ^ (κ₀ - 4)) =
      E₀ * ∑ j : Fin n, ĝ j ^ (κ₀ - 6) := by
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm, ← Real.rpow_neg_ofNat, ← Real.rpow_add (h.ref_pos (j.isLt.le.trans hn))]
  ring_nf

end ParameterSystem.IsAdmissible

/-- Core `prop:lower-scale-chain`. The smooth estimate has the additional factor four
inside the square. Replace `δ_Z` by its upper bound `D = δ_X` and `t_*` by one. -/
theorem FinerBound.of_smooth {b e Λ D δ r t c : ℝ} (he : 0 ≤ e) (hΛ : 0 ≤ Λ)
    (hδ : δ ∈ Set.Icc 0 D) (hr : 0 < r) (ht : t ∈ Set.Icc 0 1) (hb : b ≤ 2 * e)
    (hf : δ * (r⁻¹ * t) ≤ 1 / 2048 →
      Λ * δ * (3 * r⁻¹ ^ 2 * t + (r⁻¹ * t) ^ 2) ≤ 1 / 4 → δ ≤ c * r →
      b ≤ 32 * e * (Λ * δ * 4 * r⁻¹ ^ 2 * t) ^ 2) :
    FinerBound b e (4 * Λ) D 1 r c := by
  refine ⟨hb, fun hs hσ hc ↦ ?_⟩
  have hd := hδ.1
  have hd' := hδ.2
  have hD := hd.trans hd'
  have ht₀ := ht.1
  have ht₁ := ht.2
  have hrt : r⁻¹ * t ≤ r⁻¹ := mul_le_of_le_one_right (by positivity) ht₁
  rw [one_div] at hs hσ
  have h₁ : δ * (r⁻¹ * t) ≤ 1 / 2048 := (by gcongr : δ * (r⁻¹ * t) ≤ D * r⁻¹).trans hs
  have h₂ : Λ * δ * (3 * r⁻¹ ^ 2 * t + (r⁻¹ * t) ^ 2) ≤ 1 / 4 := by
    calc
      _ ≤ Λ * D * (3 * r⁻¹ ^ 2 * 1 + r⁻¹ ^ 2) := by gcongr
      _ = 4 * Λ * D * (r ^ 2)⁻¹ := by rw [← inv_pow]; ring
      _ ≤ 2 * (4 * Λ) * D * (r ^ 2)⁻¹ := by
        rw [mul_assoc 2, mul_assoc 2]
        exact le_mul_of_one_le_left (by positivity) one_le_two
      _ ≤ _ := hσ
  refine (hf h₁ h₂ (hd'.trans hc)).trans ?_
  calc
    _ ≤ 32 * e * (Λ * D * 4 * r⁻¹ ^ 2 * 1) ^ 2 := by gcongr
    _ = _ := by field_simp

/-- The uniform comparison in the remark after Core `lem:finer-sum`. Only the quadratic
term of `finerConst` depends on the inverse radius. -/
theorem finerConst_le_inv_sq_mul {Λ K lam g c : ℝ} (hg : g ∈ Set.Ioc 0 1)
    (hΛ : 0 ≤ Λ) (hK : Λ * g ≤ K) :
    finerConst Λ lam 1 c ≤ g ^ (-2 : ℤ) * finerConst K lam 1 c := by
  have hg₀ := hg.1
  have hg₁ : g ^ 2 ≤ 1 := pow_le_one₀ hg₀.le hg.2
  rw [zpow_neg, zpow_ofNat, le_inv_mul_iff₀ (by positivity)]
  have hsq := pow_le_pow_left₀ (mul_nonneg hΛ hg₀.le) hK 2
  unfold finerConst
  calc
    _ = 2 * (g ^ 2 * (4096 * lam) ^ 4 + (8 * lam) ^ 2 * (Λ * g) ^ 2 +
        g ^ 2 * (lam / c) ^ 4) := by ring
    _ ≤ 2 * (1 * (4096 * lam) ^ 4 + (8 * lam) ^ 2 * K ^ 2 +
        1 * (lam / c) ^ 4) := by gcongr
    _ = _ := by ring

namespace CubeSystem

/-- Core `prop:lower-scale-chain`. Count the points of scale `j` in a cube of `π_i`. -/
theorem card_pointsIn_pi_of_le {C : CubeSystem} {j i : ℕ} (hji : j ≤ i) (hi : i ≤ C.k)
    (Q : (C.pi i hi).Idx) :
    #((C.cells j (hji.trans hi)).pointsIn ((C.pi i hi).sites Q)) =
      C.M ^ 4 * (C.L ^ (i - j)) ^ 4 := by
  rw [← CubeGrid.unionSites_singleton, CubeGrid.card_pointsIn_unionSites
    ((Scales.cells_side_dvd_cells _ hi hji).trans (cells_side_dvd_pi hi)), card_singleton,
    one_mul, pi_side, Scales.cells_side, Nat.mul_div_assoc _ (pow_dvd_pow C.L hji),
    Nat.pow_div hji C.L_pos, mul_pow]

end CubeSystem

/-- The coefficient per layer point in Core `prop:lower-scale-chain`. The first term
covers the two adjacent scales, the second the finer scales, the last the action.
Here `K` bounds `ĝ_j C_F L⁶ C_J / ρ₂,j` and `B Eᶜ_j` bounds `|βᶜ_j|`. -/
def secondFamilyConst (L : ℕ) (K lam c B : ℝ) : ℝ :=
  (2 * (L : ℝ) ^ 4 + finerConst (4 * K) lam 1 c) * PolymerGrid.D7 + 96 * 5120 ^ 2 * B

theorem secondFamilyConst_nonneg {L : ℕ} {K lam c B : ℝ} (hB : 0 ≤ B) :
    0 ≤ secondFamilyConst L K lam c B := by
  have := PolymerGrid.D7_pos
  have : 0 ≤ finerConst (4 * K) lam 1 c := finerConst_nonneg
  unfold secondFamilyConst
  positivity

namespace Label

open CubeGrid

variable {C : CubeSystem} {n j i : ℕ} {ℓ : Label C n} {hj : j ≤ C.k}
  {κ E Λ lam c βc g K B : ℝ}

/-- The numerical hypotheses at one base point in Core `prop:lower-scale-chain`.
Take `T X` to be the supremum of the change of the term (zero for omitted terms)
and `A` that of the counterterm. The fine test uses the size and smallness conditions
of `TrivTerm.finer_smooth_pair`. The action bound uses `Label.IsCutoff.norm_counterterm_le`
with `t_* + ρ₁,i ≤ 1`. Below layer `j`, the domain sum is empty and only the crude action
bound is needed. -/
structure SecondFamilyBound (ℓ : Label C n) (hj : j ≤ C.k) (z : (C.cells j hj).Idx)
    (i : ℕ) (κ E Λ lam c βc : ℝ) (T : Finset (C.pi j hj).Idx → ℝ) (A : ℝ) : Prop where
  crude : ∀ X ∈ ℓ.baseDomains hj z, T X ≤ 2 * (E * exp (-(κ * (C.pi j hj).linSize X)))
  fine : j + 2 ≤ i → ∀ X ∈ ℓ.baseDomains hj z,
    ∃ δ ∈ Set.Icc 0 (lam * (1 + (C.pi j hj).linSize X)), ∃ t ∈ Set.Icc (0 : ℝ) 1,
      δ * (((C.L : ℝ) ^ (i - j))⁻¹ * t) ≤ 1 / 2048 →
      Λ * δ * (3 * ((C.L : ℝ) ^ (i - j))⁻¹ ^ 2 * t + (((C.L : ℝ) ^ (i - j))⁻¹ * t) ^ 2) ≤
        1 / 4 → δ ≤ c * (C.L : ℝ) ^ (i - j) →
      T X ≤ 32 * (E * exp (-(κ * (C.pi j hj).linSize X))) *
        (Λ * δ * 4 * ((C.L : ℝ) ^ (i - j))⁻¹ ^ 2 * t) ^ 2
  action : A ≤ 96 * 5120 ^ 2 * |βc| * ((C.L : ℝ) ^ (i - j))⁻¹ ^ 4

namespace SecondFamilyBound

private theorem one_le_inv_sq (hg : g ∈ Set.Ioc 0 1) : 1 ≤ g ^ (-2 : ℤ) := by
  rw [zpow_neg, zpow_ofNat]
  exact one_le_inv₀ (pow_pos hg.1 2) |>.2 (pow_le_one₀ hg.1.le hg.2)

/-- Core `prop:lower-scale-chain` at one base point, before cancelling the number
of points. The factor `(a_j / a_i)⁴` is one for the crude bound below layer `j`. -/
theorem sum_baseDomains_add_le {z : (C.cells j hj).Idx} {T : Finset (C.pi j hj).Idx → ℝ}
    {A : ℝ} (h : ℓ.SecondFamilyBound hj z i κ E Λ lam c βc T A)
    (hκ : kappaC + 4 ≤ κ) (hE : 0 ≤ E) (hΛ : 0 ≤ Λ) (hlam : 0 ≤ lam) (hc : 0 < c)
    (hg : g ∈ Set.Ioc 0 1) (hK : Λ * g ≤ K) (hβ : |βc| ≤ B * E) :
    (∑ X ∈ ℓ.baseDomains hj z, T X) + A ≤
      secondFamilyConst C.L K lam c B * (g ^ (-2 : ℤ) * E) / ((C.L : ℝ) ^ (i - j)) ^ 4 := by
  let r := (C.L : ℝ) ^ (i - j)
  have hL : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
  have hr : 1 ≤ r := one_le_pow₀ hL
  have hr₀ := zero_lt_one.trans_le hr
  have hg₁ := one_le_inv_sq hg
  have hg₀ := zero_le_one.trans hg₁
  let F := finerConst (4 * K) lam 1 c
  have hF : 0 ≤ F := finerConst_nonneg
  let D := 2 * (C.L : ℝ) ^ 4 + F
  have hD : 0 ≤ D := by unfold D; positivity
  have hs : ∀ X ∈ ℓ.baseDomains hj z, Cubes.IsConn X ∧
      (C.pi j hj).cubeOf ((C.cells j hj).centre z) ∈ X := by
    intro X hX
    obtain ⟨hX, hz, -⟩ := mem_filter.1 hX
    exact ⟨Cubes.mem_domains.1 hX, mem_unionSites.1 (mem_pointsIn.1 hz)⟩
  have hterm : ∀ X ∈ ℓ.baseDomains hj z,
      T X ≤ D * (g ^ (-2 : ℤ) * E) / r ^ 4 * exp (-((κ - 4) * (C.pi j hj).linSize X)) := by
    intro X hX
    have hd := (C.pi j hj).linSize_nonneg X
    by_cases hji : j + 2 ≤ i
    · obtain ⟨δ, hδ, t, ht, hf⟩ := h.fine hji X hX
      have hb := FinerBound.of_smooth (by positivity) hΛ hδ hr₀ ht (h.crude X hX) hf
      refine (hb.le_exp hE (by positivity) hlam zero_le_one hc hd hr).trans ?_
      have hFc : finerConst (4 * Λ) lam 1 c ≤ g ^ (-2 : ℤ) * F :=
        finerConst_le_inv_sq_mul hg (by positivity) (by rw [mul_assoc]; gcongr)
      have hFD : F ≤ D := le_add_of_nonneg_left (by positivity)
      have he : E * finerConst (4 * Λ) lam 1 c ≤ D * (g ^ (-2 : ℤ) * E) := by
        rw [mul_comm D, mul_comm (g ^ (-2 : ℤ)), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hFc.trans (mul_le_mul_of_nonneg_left hFD hg₀)) hE
      gcongr
    · have hrl : r ≤ C.L := (pow_le_pow_right₀ hL (show i - j ≤ 1 by omega)).trans_eq
        (pow_one _)
      have hD' : 2 * r ^ 4 ≤ D := (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr₀.le hrl 4) zero_le_two).trans (le_add_of_nonneg_right hF)
      have he : 2 * E ≤ D * (g ^ (-2 : ℤ) * E) / r ^ 4 := by
        rw [le_div_iff₀ (by positivity), mul_right_comm]
        exact mul_le_mul hD' (le_mul_of_one_le_left hE hg₁) hE hD
      refine (h.crude X hX).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul he (exp_le_exp.2 (by linarith only [hd]))
        (exp_pos _).le (by positivity)
  have ha : A ≤ 96 * 5120 ^ 2 * B * (g ^ (-2 : ℤ) * E) / r ^ 4 := by
    refine h.action.trans ?_
    rw [inv_pow, ← div_eq_mul_inv]
    have hβ' : |βc| ≤ B * (g ^ (-2 : ℤ) * E) :=
      hβ.trans (by
        rw [mul_left_comm B]
        exact le_mul_of_one_le_left ((abs_nonneg βc).trans hβ) hg₁)
    rw [mul_assoc (96 * 5120 ^ 2) B]
    gcongr
  refine (add_le_add (sum_le_of_mem_cube (κ := κ - 4) (by linarith) hs
    (by positivity) hterm) ha).trans_eq ?_
  change _ = (D * PolymerGrid.D7 + _) * _ / r ^ 4
  ring

variable {T : (C.cells j hj).Idx → Finset (C.pi j hj).Idx → ℝ}
  {A : (C.cells j hj).Idx → ℝ}

/-- Cancel the count of base points against the fourth power in Core
`prop:lower-scale-chain`, for any collection with at most `m` layer cells' worth of points. -/
theorem sum_le {s : Finset (C.cells j hj).Idx} {m : ℕ}
    (hs : #s ≤ m * (C.L ^ (i - j)) ^ 4)
    (h : ∀ z ∈ s, ℓ.SecondFamilyBound hj z i κ E Λ lam c βc (T z) (A z))
    (hκ : kappaC + 4 ≤ κ) (hE : 0 ≤ E) (hΛ : 0 ≤ Λ) (hlam : 0 ≤ lam) (hc : 0 < c)
    (hg : g ∈ Set.Ioc 0 1) (hK : Λ * g ≤ K) (hB : 0 ≤ B) (hβ : |βc| ≤ B * E) :
    ∑ z ∈ s, ((∑ X ∈ ℓ.baseDomains hj z, T z X) + A z) ≤
      secondFamilyConst C.L K lam c B * (g ^ (-2 : ℤ) * E) * m := by
  refine (sum_le_sum fun z hz ↦
    (h z hz).sum_baseDomains_add_le hκ hE hΛ hlam hc hg hK hβ).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hL : 0 < (C.L : ℝ) := by exact_mod_cast C.L_pos
  have hg₀ := hg.1
  have hF : 0 ≤ secondFamilyConst C.L K lam c B := secondFamilyConst_nonneg hB
  have hs' : (#s : ℝ) ≤ m * ((C.L : ℝ) ^ (i - j)) ^ 4 := by exact_mod_cast hs
  refine (mul_le_mul_of_nonneg_right hs' (by positivity)).trans_eq ?_
  field_simp

/-- Core `prop:lower-scale-chain`, both contributions in a cube of `π_i`. There are
exactly `M⁴` base points per fine cube, improving the `2⁹ M⁴` allowance of the text. -/
theorem sum_cube_le (hji : j ≤ i) (hi : i ≤ C.k) (Q : (C.pi i hi).Idx)
    (h : ∀ z ∈ (C.cells j hj).pointsIn ((C.pi i hi).sites Q),
      ℓ.SecondFamilyBound hj z i κ E Λ lam c βc (T z) (A z))
    (hκ : kappaC + 4 ≤ κ) (hE : 0 ≤ E) (hΛ : 0 ≤ Λ) (hlam : 0 ≤ lam) (hc : 0 < c)
    (hg : g ∈ Set.Ioc 0 1) (hK : Λ * g ≤ K) (hB : 0 ≤ B) (hβ : |βc| ≤ B * E) :
    ∑ z ∈ (C.cells j hj).pointsIn ((C.pi i hi).sites Q),
        ((∑ X ∈ ℓ.baseDomains hj z, T z X) + A z) ≤
      secondFamilyConst C.L K lam c B * (g ^ (-2 : ℤ) * E) * (C.M : ℝ) ^ 4 := by
  simpa only [Nat.cast_pow] using sum_le (CubeSystem.card_pointsIn_pi_of_le hji hi Q).le
    h hκ hE hΛ hlam hc hg hK hB hβ

end SecondFamilyBound

/-- Core `prop:lower-scale-chain` for actual cutoff actions in one cube. The pair
and the set on which it is represented may depend on the base point. -/
theorem IsCutoff.sum_norm_counterterm_le {N : ℕ} [NeZero N] {G : GaugeGroup N}
    {φ : Site C.size → ℝ} (hφ : ℓ.IsCutoff j hj φ)
    (hji : j ≤ i) (hi : i ≤ C.k) (Q : (C.pi i hi).Idx)
    {Y : (C.cells j hj).Idx → Finset (Site C.size)} {p : ∀ z, PairOn N (Y z)}
    {β h t β' : ℝ} (he : h = C.spacing j / C.spacing i)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : h * t ≤ 1 / 2048)
    (hrep : ∀ z ∈ (C.cells j hj).pointsIn ((C.pi i hi).sites Q),
      ∃ v : Site C.size → G.carrier, ∃ D F, IsSmoothPairRep j β h t β' (p z) v D F)
    (hY : ∀ z ∈ (C.cells j hj).pointsIn ((C.pi i hi).sites Q), (C.pi j hj).unionSites
      (Cubes.enlarge {(C.pi j hj).cubeOf ((C.cells j hj).centre z)}) ⊆ Y z)
    (βc : ℝ) :
    ∑ z ∈ (C.cells j hj).pointsIn ((C.pi i hi).sites Q),
      ‖-(βc : ℂ) * weightedAction (φ * (C.cells j hj).hat z) (p z).toConfig‖ ≤
        96 * 5120 ^ 2 * |βc| * (C.M : ℝ) ^ 4 * t ^ 2 := by
  refine (sum_le_card_nsmul _ _ (96 * 5120 ^ 2 * |βc| * h ^ 4 * t ^ 2) ?_).trans_eq ?_
  · intro z hz
    obtain ⟨v, D, F, H⟩ := hrep z hz
    exact hφ.norm_counterterm_le H hji he ht hs (hY z hz) βc
  · rw [nsmul_eq_mul, CubeSystem.card_pointsIn_pi_of_le hji hi, he,
      C.spacing_div_spacing_eq_inv_pow hji]
    push_cast
    have hL : 0 < (C.L : ℝ) := by exact_mod_cast C.L_pos
    field_simp

/-- Core `eq:layers` in `prop:lower-scale-chain`. In layer `i ≥ j` count all the fine
points per layer cell. For `i < j`, relevant for the cutoff hats, there is at most one. -/
theorem card_pointsIn_layerOf_le (ℓ : Label C n) (hj : j ≤ C.k) (hi : i ≤ n)
    (Δ : (C.pi n ℓ.ord_le).Idx) :
    #((C.cells j hj).pointsIn (layerOf ℓ.Ω n ((C.pi n ℓ.ord_le).sites Δ) i)) ≤
      ℓ.toDomainSeq.layerCount (hi.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).sites Δ) *
        (C.L ^ (i - j)) ^ 4 := by
  have hik := hi.trans ℓ.ord_le
  let X := (C.pi n ℓ.ord_le).sites Δ
  have hu : (C.cells i hik).IsUnion (layerOf ℓ.Ω n X i) := by
    rw [ℓ.layerOf_eq hi]
    exact ((isUnion_sites Δ).of_dvd ((Scales.cells_side_dvd_cells hik ℓ.ord_le hi).trans
      (CubeSystem.cells_side_dvd_pi ℓ.ord_le))).inter
        ((ℓ.toDomainSeq.isUnion_cells hik).sdiff (ℓ.toDomainSeq.isUnion_cells_succ hik))
  have he : (C.cells i hik).inner (layerOf ℓ.Ω n X i) =
      ℓ.toDomainSeq.layer i hik ∩ (C.cells i hik).pointsIn X := by
    ext y
    rw [mem_inner, mem_inter, mem_pointsIn, DomainSeq.mem_layer, ← hu.centre_mem_iff,
      ℓ.layerOf_eq hi, mem_inter, and_comm]
    rfl
  change #((C.cells j hj).pointsIn (layerOf ℓ.Ω n X i)) ≤
    ℓ.toDomainSeq.layerCount hik X * _
  rw [DomainSeq.layerCount, ← he]
  rcases le_total j i with hji | hij
  · rw [hu.card_pointsIn (Scales.cells_side_dvd_cells hj hik hji),
      Scales.cells_side, Scales.cells_side, Nat.pow_div hji C.L_pos]
  rw [Nat.sub_eq_zero_of_le hij, pow_zero, one_pow, mul_one]
  refine card_le_card_of_injOn (fun z ↦ (C.cells i hik).cubeOf ((C.cells j hj).centre z))
    (fun z hz ↦ mem_inner.2 (hu _ (mem_pointsIn.1 hz))) fun z _ z' _ heq ↦ ?_
  apply (C.cells j hj).centre_injective
  simpa only [Scales.centre_cubeOf_centre hik hj hij] using
    congrArg (C.cells i hik).centre heq

/-- One scale of Core `eq:lower-scale-chain`, summing both contributions in `Δ`.
The bound is needed only at the layer to which the base point belongs. -/
theorem SecondFamilyBound.sum_layers_le (Δ : (C.pi n ℓ.ord_le).Idx)
    {T : (C.cells j hj).Idx → Finset (C.pi j hj).Idx → ℝ} {A : (C.cells j hj).Idx → ℝ}
    (h : ∀ i ≤ n, ∀ z ∈ (C.cells j hj).pointsIn (layerOf ℓ.Ω n ((C.pi n ℓ.ord_le).sites Δ) i),
      ℓ.SecondFamilyBound hj z i κ E Λ lam c βc (T z) (A z))
    (hκ : kappaC + 4 ≤ κ) (hE : 0 ≤ E) (hΛ : 0 ≤ Λ) (hlam : 0 ≤ lam) (hc : 0 < c)
    (hg : g ∈ Set.Ioc 0 1) (hK : Λ * g ≤ K) (hB : 0 ≤ B) (hβ : |βc| ≤ B * E) :
    ∑ z ∈ (C.cells j hj).pointsIn ((C.pi n ℓ.ord_le).sites Δ),
        ((∑ X ∈ ℓ.baseDomains hj z, T z X) + A z) ≤
      secondFamilyConst C.L K lam c B * (g ^ (-2 : ℤ) * E) *
        ∑ i : Fin (n + 1), (ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
          ((C.pi n ℓ.ord_le).sites Δ) : ℝ) := by
  have hΩ : (C.pi n ℓ.ord_le).sites Δ ⊆ ℓ.Ω 0 := ℓ.Ω_zero.symm ▸ subset_univ _
  rw [sum_pointsIn_layerOf hΩ, filter_true_of_mem (fun _ _ ↦ Nat.zero_le _), mul_sum]
  exact sum_le_sum fun i _ ↦ sum_le (ℓ.card_pointsIn_layerOf_le hj (Nat.lt_succ_iff.1 i.2) Δ)
    (h i (Nat.lt_succ_iff.1 i.2)) hκ hE hΛ hlam hc hg hK hB hβ

end Label

/-- The lower bound on the radius in the remark after Core `lem:finer-sum`.
Here `cρ = c𝔈 Cα₀ / f𝔈`. -/
theorem ParameterSystem.IsAdmissible.mul_ref_le_radius {a : AdmissibleConstants}
    {P : ParameterSystem} {ĝ : ℕ → ℝ} (h : P.IsAdmissible a ĝ)
    (hγ : a.γ ≤ exp (-(1 / 2))) (hq : 0 ≤ a.q₀) {j : ℕ} (hj : j ≤ P.k)
    {cρ : ℝ} (hcρ : 0 ≤ cρ) :
    cρ * ĝ j ≤ couplingThreshold cρ a.q₀ (ĝ j) :=
  le_mul_of_one_le_right (mul_nonneg hcρ (h.ref_pos hj).le)
    (Real.one_le_rpow (h.one_le_log_ref hγ hj) hq)

/-- The weight of Core `eq:finer-sigma` costs at most one inverse coupling. -/
theorem finerWeight_mul_le {N L : ℕ} {CJ g cρ ρ : ℝ} (hJ : 0 ≤ CJ) (hg : 0 < g)
    (hcρ : 0 < cρ) (hρ : cρ * g ≤ ρ) :
    finerWeight N L CJ ρ * g ≤ finerWeight N L CJ cρ := by
  have hr := (mul_pos hcρ hg).trans_le hρ
  unfold finerWeight
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hr hcρ, mul_assoc, mul_comm g]
  exact mul_le_mul_of_nonneg_left hρ (by positivity)

/-- **The second family of Core `eq:lower-scale-chain`**, including the counterterms.
The constant precedes the coupling, system, order, label and cube. Use all scales below
`n`, or just the positive ones as in `def:lower-cells`. The input bounds are numerical,
so they apply also to suprema over the different pairs read by the chains. The radius
hypothesis holds for the radii of the remark after `lem:finer-sum` by `mul_ref_le_radius`. -/
theorem exists_secondFamily_sum_le (N L M : ℕ) {cg κ₀ E₀ CJ cρ c B : ℝ}
    (hcg₀ : 0 < cg)
    (hκ₀ : 8 < κ₀) (hE₀ : 0 ≤ E₀) (hJ : 0 ≤ CJ) (hcρ : 0 < cρ) (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {a : AdmissibleConstants} {P : ParameterSystem} {ĝ : ℕ → ℝ},
      P.IsAdmissible a ĝ → a.cg = cg → P.L = L → P.M = M → ĝ P.k ≤ 1 →
      ∀ {n : ℕ} (ℓ : Label P.toCubeSystem n) (Δ : (P.pi n ℓ.ord_le).Idx)
        (J : Finset (Fin n)) (κ : ℝ) (ρ βc : ℕ → ℝ)
        (T : (j : Fin n) → (P.cells j (j.isLt.le.trans ℓ.ord_le)).Idx →
          Finset (P.pi j (j.isLt.le.trans ℓ.ord_le)).Idx → ℝ)
        (A : (j : Fin n) → (P.cells j (j.isLt.le.trans ℓ.ord_le)).Idx → ℝ),
      kappaC + 4 ≤ κ → (∀ j ∈ J, cρ * ĝ j ≤ ρ j) →
      (∀ j ∈ J, |βc j| ≤ B * (E₀ * ĝ j ^ (κ₀ - 4))) →
      (∀ j ∈ J, ∀ i ≤ n, ∀ z ∈ (P.cells j (j.isLt.le.trans ℓ.ord_le)).pointsIn
          (layerOf ℓ.Ω n ((P.pi n ℓ.ord_le).sites Δ) i),
        ℓ.SecondFamilyBound (j.isLt.le.trans ℓ.ord_le) z i κ (E₀ * ĝ j ^ (κ₀ - 4))
          (finerWeight N P.L CJ (ρ j)) (5 * 2 ^ 9 * P.L * P.M) c (βc j) (T j z) (A j z)) →
      ∑ j ∈ J, ∑ z ∈ (P.cells j (j.isLt.le.trans ℓ.ord_le)).pointsIn ((P.pi n ℓ.ord_le).sites Δ),
        ((∑ X ∈ ℓ.baseDomains (j.isLt.le.trans ℓ.ord_le) z, T j z X) + A j z) ≤
          D * ∑ i : Fin (n + 1), (ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
            ((P.pi n ℓ.ord_le).sites Δ) : ℝ) := by
  let K := finerWeight N L CJ cρ
  let lam : ℝ := 5 * 2 ^ 9 * L * M
  let F := secondFamilyConst L K lam c B
  let S := ∑' m : ℕ, (cg * m) ^ (-(κ₀ - 6) / 2)
  have hF : 0 ≤ F := secondFamilyConst_nonneg hB
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  refine ⟨F * (E₀ * S), by positivity, ?_⟩
  intro a P ĝ ha hcg hL hM hγ n ℓ Δ J κ ρ βc T A hκ hρ hβ h
  have hg (j : Fin n) : ĝ j ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨ha.ref_pos (j.isLt.le.trans ℓ.ord_le),
      (ha.ref_mono (j.isLt.le.trans ℓ.ord_le) le_rfl).trans hγ⟩
  have hscale : ∑ j ∈ J, ĝ j ^ (-2 : ℤ) * (E₀ * ĝ j ^ (κ₀ - 4)) ≤ E₀ * S := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ J) ?_).trans ?_
    · intro j _ _
      have := (hg j).1
      positivity
    rw [ha.sum_secondFamily_eq ℓ.ord_le]
    refine mul_le_mul_of_nonneg_left ?_ hE₀
    unfold S
    rw [← hcg]
    exact ha.sum_ref_rpow_le ℓ.ord_le (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hscale hF) (by positivity))
  rw [mul_sum J, sum_mul]
  rw [hL, hM] at h
  refine sum_le_sum fun j hj ↦ ?_
  have hr := (mul_pos hcρ (hg j).1).trans_le (hρ j hj)
  have hgj := (hg j).1
  have he : F = secondFamilyConst P.L K lam c B := by rw [hL]
  rw [he]
  exact Label.SecondFamilyBound.sum_layers_le Δ (h j hj) hκ (by positivity)
    (by unfold finerWeight; positivity) (by positivity) hc (hg j)
    (finerWeight_mul_le hJ hgj hcρ (hρ j hj)) hB (hβ j hj)

end CoreLean.WilsonLoop

end
