module

public import CoreLean.WilsonLoop.Core.CurrentAffinePart
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.WeightedCubic

/-!
# The current of a field on two lattices: the cubic part and the lift

Supplement `S-lem:two-lattice-current` (iii), Steps 1, 3 and 4, at the trivial configuration.

The remainder `𝐅(1, 𝐁)` of the current on a lattice of the spacing `a` is, in the units of a
spacing `w ≥ 2a`, its cubic part `𝐅_μ(ĝ, Ĝ)` at the data `ĝ = w g`, `Ĝ = w² G` of the values and
the first differences of `𝐁` at the first end of the bond, up to `O((a/w)^β ϱ²)`.  The cubic part
`𝐅_μ = Φ^{(3,0)}_μ + Φ^{(1,1)}_μ` is the part of the weighted degree three of the function `Φ_μ` of
the affine data (`affineCurrentRemainder`); it does not depend on the lattice.  Hence the
remainders of two forms on two lattices, with nearby data, are close (Step 3), and so is the
remainder on the coarse lattice to the weighted sum of the remainders on the fine lattice, for
weights of the sum one (Step 4).

## Main statements

* `norm_pow_three_smul_currentRemainder_affinePart_sub_weightedCubic_le`: Step 1 on a lattice,
  `‖w³ 𝐅(1, 𝐁^b)(μ, x) - 𝐅_μ(ĝ, Ĝ)‖ ≤ 18 C₈ (a/w) σ²`.
* `norm_pow_three_smul_currentRemainder_sub_weightedCubic_le`: Steps 1 and 2,
  `‖w³ 𝐅(1, 𝐁)(μ, x) - 𝐅_μ(ĝ, Ĝ)‖ ≤ 18 C₈ ((a/w)^β + a/w) ϱ²`.
* `norm_pow_three_smul_currentRemainder_sub_currentRemainder_le`: Step 3, for two forms on two
  lattices.
* `Finset.norm_sum_smul_sub_le_of_sum_eq_one`: Step 4, for real weights of the sum one.

## Implementation notes

* `C₈ = 512N` and `c₆ = (48√N)⁻¹`, as in `CoreLean.WilsonLoop.Core.CurrentUnitFunction`.  The
  bound of `Φ_μ` is `S_Φ = C₈ c₆²`, so that the constant `18 S_Φ / c₆²` of the Taylor remainder
  is `18 C₈`, and the Lipschitz constant `max (9/2 S_Φ c₆⁻³) (8 S_Φ c₆⁻²)` of `𝐅_μ` is
  `(9/2) C₈ c₆⁻¹ = 2304 N · 48√N`.
* The spacing `a` is real and positive, as on the lattices of the source.
* The data `(ĝ, Ĝ)` are elements of `(𝔤^c)⁴ × (𝔤^c)^{4 × 4}` given with their values; no new
  definition is needed.

## References

* Supplement `S-lem:two-lattice-current` (iii), Steps 1, 3 and 4.
* Core `lem:current-expansion`(i), `eq:current-remainder`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Finset

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **A combination with real weights of the sum one is as close to a point as its terms, up to
the total variation of the weights** (Supplement `S-lem:two-lattice-current` (iii), Step 4): if
`Σ w_i = 1` and `‖f_i - v‖ ≤ K` whenever `w_i ≠ 0`, then `‖Σ w_i f_i - v‖ ≤ (Σ |w_i|) K`. -/
theorem norm_sum_smul_sub_le_of_sum_eq_one {s : Finset ι} {w : ι → ℝ} {f : ι → E} {v : E}
    {K : ℝ} (hw : ∑ i ∈ s, w i = 1) (hf : ∀ i ∈ s, w i ≠ 0 → ‖f i - v‖ ≤ K) :
    ‖∑ i ∈ s, (w i : 𝕜) • f i - v‖ ≤ (∑ i ∈ s, |w i|) * K := by
  have e : ∑ i ∈ s, (w i : 𝕜) • f i - v = ∑ i ∈ s, (w i : 𝕜) • (f i - v) := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, ← RCLike.ofReal_sum, hw,
      RCLike.ofReal_one, one_smul]
  rw [e, sum_mul]
  refine norm_sum_le_of_le _ fun i hi ↦ ?_
  rw [norm_smul, RCLike.norm_ofReal]
  rcases eq_or_ne (w i) 0 with h | h
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (hf i hi h) (abs_nonneg _)

end Finset

namespace CoreLean.WilsonLoop

open _root_.CoreLean.LatticePaths

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "𝔤c" => GaugeGroup.lieCSubmodule hG

/-! ### The cubic part of `Φ_μ` -/

section Cubic

variable [NeZero N]

private theorem c₆_pos : 0 < 1 / (48 * Real.sqrt N) := by
  have := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N) : (0 : ℝ) < N)
  positivity

/-- The vanishing parts of the weights `0`, `1`, `2` of `Φ_μ` along a quadratic curve. -/
private theorem iteratedDeriv_affineCurrentRemainder_eq_zero (μ : Fin 4) (g : Fin 4 → 𝔤c)
    (H : Fin 4 → Fin 4 → 𝔤c) :
    ∀ k ≤ 2, iteratedDeriv k (fun s : ℂ ↦ affineCurrentRemainder hG μ (s • g, s ^ 2 • H)) 0 =
      0 :=
  Complex.iteratedDeriv_comp_quadratic_eq_zero_of_isBigO
    (analyticOnNhd_affineCurrentRemainder hG μ 0 trivial)
    (affineCurrentRemainder_smul_isBigO hG μ g H)

/-- **The Lipschitz bound of the cubic part `𝐅_μ`** (Supplement `S-lem:two-lattice-current`
(iii), Step 1), by Cauchy's estimates: with `C₈ = 512N` and `c₆ = (48√N)⁻¹`,
`‖𝐅_μ(g, G) - 𝐅_μ(g', G')‖ ≤ (9/2) C₈ c₆⁻¹ ((|g| + |g'|)²|g - g'| + |G||g - g'| + |g'||G - G'|)`. -/
theorem norm_weightedCubic_affineCurrentRemainder_sub_le (μ : Fin 4) (g g' : Fin 4 → 𝔤c)
    (H H' : Fin 4 → Fin 4 → 𝔤c) :
    ‖Complex.weightedCubic (affineCurrentRemainder hG μ) g H -
        Complex.weightedCubic (affineCurrentRemainder hG μ) g' H'‖ ≤
      2304 * N * (48 * Real.sqrt N) *
        ((‖g‖ + ‖g'‖) ^ 2 * ‖g - g'‖ + ‖H‖ * ‖g - g'‖ + ‖g'‖ * ‖H - H'‖) := by
  have hc := c₆_pos (N := N)
  refine (Complex.norm_weightedCubic_sub_le hc
    ((analyticOnNhd_affineCurrentRemainder hG μ).mono (Set.subset_univ _))
    (fun p hp ↦ norm_affineCurrentRemainder_le_const hG μ p hp.le) g g' H H').trans ?_
  gcongr
  have hN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  refine max_le (le_of_eq ?_) ?_
  · field_simp
    ring
  · rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith

end Cubic

/-! ### Step 1 on a lattice -/

variable {n : ℕ} [NeZero n]

/-- The unit values of the affine part at the spacing `a` are the affine data `(t ĝ, t² Ĝ)`, for the
data `ĝ = w g`, `Ĝ = w² G` in the units of `w` and `t = a/w`. -/
private theorem pow_three_smul_currentRemainder_affinePart_eq (hn : 2 < n) {a w : ℝ} (ha : 0 < a)
    (hw : 0 < w) {A : Form1 N n} {μ : Fin 4} {x : Site n} {g : Fin 4 → 𝔤c}
    {H : Fin 4 → Fin 4 → 𝔤c} (hg : ∀ κ, (g κ : Mat) = (w : ℂ) • A κ x)
    (hH : ∀ κ l, (H κ l : Mat) = (w : ℂ) ^ 2 • Dfw (a : ℂ) 1 κ (A l) x) :
    (w : ℂ) ^ 3 • currentRemainder (a : ℂ) hG 1 (affinePart (a : ℂ) A x) μ x =
      (((a / w : ℝ) : ℂ) ^ 3)⁻¹ •
        affineCurrentRemainder hG μ (((a / w : ℝ) : ℂ) • g, ((a / w : ℝ) : ℂ) ^ 2 • H) := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hw' : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
  have e := pow_three_smul_currentRemainder_affinePart hG hn ha' A μ x
  have hs : (w : ℂ) ^ 3 = (((a / w : ℝ) : ℂ) ^ 3)⁻¹ * (a : ℂ) ^ 3 := by
    push_cast
    field_simp
  have e₁ : (fun κ ↦ (a : ℂ) • A κ (ofs x 0)) = fun κ ↦ ((((a / w : ℝ) : ℂ) • g) κ : Mat) := by
    funext κ
    simp only [Pi.smul_apply, Submodule.coe_smul, hg, ofs_zero, smul_smul]
    congr 1
    push_cast
    field_simp
  have e₂ : (fun κ l ↦ offsetDiff (fun b ↦ (a : ℂ) • A b.1 (ofs x b.2)) κ l 0) =
      fun κ l ↦ ((((a / w : ℝ) : ℂ) ^ 2 • H) κ l : Mat) := by
    funext κ l
    have h := Dfw_one_ofs (a : ℂ) A κ l x 0
    rw [ofs_zero] at h
    simp only [Pi.smul_apply, Submodule.coe_smul, hH, h, smul_smul, offsetDiff, ← smul_sub]
    congr 1
    push_cast
    field_simp
  rw [hs, mul_smul, e, affineCurrentRemainder, e₁, e₂]

/-- **Step 1 on a lattice** (Supplement `S-lem:two-lattice-current` (iii), Step 1): for a form of
values in `𝔤^c` on a lattice of the spacing `a ≤ w`, with the data `ĝ = w g_x(𝐁)` and
`Ĝ = w² G_x(𝐁)` of size at most `σ ≤ c₆/12`, the remainder of its affine part at `x` is the cubic
part `𝐅_μ(ĝ, Ĝ)` up to `R_a`: `‖w³ 𝐅(1, 𝐁^b)(μ, x) - 𝐅_μ(ĝ, Ĝ)‖ ≤ 18 C₈ (a/w) σ²`, `C₈ = 512N`. -/
theorem norm_pow_three_smul_currentRemainder_affinePart_sub_weightedCubic_le [NeZero N]
    (hn : 2 < n) {a w σ : ℝ} (ha : 0 < a) (haw : a ≤ w) {A : Form1 N n} {μ : Fin 4} {x : Site n}
    {g : Fin 4 → 𝔤c} {H : Fin 4 → Fin 4 → 𝔤c} (hg : ∀ κ, (g κ : Mat) = (w : ℂ) • A κ x)
    (hH : ∀ κ l, (H κ l : Mat) = (w : ℂ) ^ 2 • Dfw (a : ℂ) 1 κ (A l) x) (hgσ : ‖g‖ ≤ σ)
    (hHσ : ‖H‖ ≤ σ) (hσ : σ ≤ 1 / (48 * Real.sqrt N) / 12) :
    ‖(w : ℂ) ^ 3 • currentRemainder (a : ℂ) hG 1 (affinePart (a : ℂ) A x) μ x -
        Complex.weightedCubic (affineCurrentRemainder hG μ) g H‖ ≤
      18 * (512 * N) * (a / w) * σ ^ 2 := by
  have hw : 0 < w := ha.trans_le haw
  have hc := c₆_pos (N := N)
  rw [pow_three_smul_currentRemainder_affinePart_eq hG hn ha hw hg hH]
  refine (Complex.norm_inv_pow_three_smul_sub_weightedCubic_le hc
    ((analyticOnNhd_affineCurrentRemainder hG μ).mono (Set.subset_univ _))
    (fun p hp ↦ norm_affineCurrentRemainder_le_const hG μ p hp.le) hgσ hHσ hσ
    (iteratedDeriv_affineCurrentRemainder_eq_zero hG μ g H) (div_pos ha hw)
    ((div_le_one hw).2 haw)).trans_eq ?_
  have : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))).ne'
  field_simp

/-- Every value at the first end of the bond `(μ, 0)` lies on its star. -/
theorem mem_currentStar_zero (κ μ : Fin 4) : (κ, (0 : Fin 4 → ℤ)) ∈ currentStar μ := by
  simp only [currentStar, mem_biUnion, mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
  rcases eq_or_ne κ μ with rfl | h
  · obtain ⟨ν, hν⟩ := exists_ne κ
    exact ⟨ν, hν, 0, .inl rfl, by simp⟩
  · exact ⟨κ, h, 0, .inl rfl, by simp⟩


/-! ### Locality -/

/-- **The remainder at `U = 1` reads the star of the bond only** (Core `lem:current-expansion`(i)):
two forms which agree at the bonds of the plaquettes of the star of `(μ, x)` have the same
remainder there. -/
theorem currentRemainder_one_congr_currentStar {a : ℂ} (ha : a ≠ 0) {A A' : Form1 N n}
    {μ : Fin 4} {x : Site n} (h : ∀ b ∈ currentStar μ, A b.1 (ofs x b.2) = A' b.1 (ofs x b.2)) :
    currentRemainder a hG 1 A μ x = currentRemainder a hG 1 A' μ x := by
  refine smul_right_injective _ (pow_ne_zero 3 ha) ?_
  simp only [pow_three_smul_currentRemainder_one hG ha]
  exact dependsOn_unitCurrentRemainder hG μ fun b hb ↦ by simp only [h b hb]

/-- The offsets of the differences on the star lie in `{-1, 0, 1}⁴`. -/
theorem abs_le_one_of_mem_currentStarDiffs {μ : Fin 4} :
    ∀ d ∈ currentStarDiffs μ, ∀ i, |d.2.2 i| ≤ 1 := by
  have h (ν : Fin 4) (i : Fin 4) : |(Pi.single ν (-1) : Fin 4 → ℤ) i| ≤ 1 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  refine forall_mem_currentStarDiffs.2 fun ν _ ↦ ⟨h ν, ?_⟩
  rintro w (rfl | rfl)
  · exact ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  · exact ⟨h ν, h ν⟩

omit [NeZero n] in
include hG in
/-- A form with values in `𝔤^c` at the sites within the `ℓ^∞`-distance `2` of `x` agrees there
with a form with values in `𝔤^c` everywhere. -/
private theorem exists_forall_mem_lieC_eq {A : Form1 N n} {x : Site n}
    (hA : ∀ κ (z : Fin 4 → ℤ), (∀ i, |z i| ≤ 2) → A κ (ofs x z) ∈ G.lieC) :
    ∃ A' : Form1 N n, (∀ κ y, A' κ y ∈ G.lieC) ∧
      ∀ κ (z : Fin 4 → ℤ), (∀ i, |z i| ≤ 2) → A' κ (ofs x z) = A κ (ofs x z) := by
  classical
  refine ⟨fun κ y ↦ if A κ y ∈ G.lieC then A κ y else 0, fun κ y ↦ ?_,
    fun κ z hz ↦ by simp [hA κ z hz]⟩
  dsimp only
  split_ifs with h
  · exact h
  · exact (GaugeGroup.lieCSubmodule hG).zero_mem

/-- Two forms which agree within the `ℓ^∞`-distance `2` of `x` have the same differences within
the distance `1`. -/
private theorem Dfw_one_ofs_congr {a : ℂ} {A A' : Form1 N n} {x : Site n}
    (h : ∀ κ (z : Fin 4 → ℤ), (∀ i, |z i| ≤ 2) → A' κ (ofs x z) = A κ (ofs x z)) (κ l : Fin 4)
    {z : Fin 4 → ℤ} (hz : ∀ i, |z i| ≤ 1) :
    Dfw a 1 κ (A' l) (ofs x z) = Dfw a 1 κ (A l) (ofs x z) := by
  have hz' : ∀ i, |(z + Pi.single κ 1 : Fin 4 → ℤ) i| ≤ 2 := fun i ↦ by
    have : |(Pi.single κ 1 : Fin 4 → ℤ) i| ≤ 1 := by rw [Pi.single_apply]; split_ifs <;> simp
    exact (abs_add_le _ _).trans (by linarith [hz i])
  rw [Dfw_one_ofs, Dfw_one_ofs]
  simp only [offsetDiff, h l _ hz', h l z fun i ↦ (hz i).trans one_le_two]

/-! ### Steps 1 and 2: the current and its cubic part -/

/-- Steps 1 and 2 for a form with values in `𝔤^c` everywhere. -/
private theorem norm_pow_three_smul_currentRemainder_sub_weightedCubic_le_of_forall [NeZero N]
    (hn : 2 < n) {a w ϱ β : ℝ} (ha : 0 < a) (haw : 2 * a ≤ w) (hβ : 0 ≤ β) {A : Form1 N n}
    (hA : ∀ κ y, A κ y ∈ G.lieC) {μ : Fin 4} {x : Site n}
    (hϱ : ϱ ≤ 1 / (48 * Real.sqrt N) / 12)
    (h₀ : ∀ b ∈ currentStar μ, w * ‖A b.1 (ofs x b.2)‖ ≤ ϱ)
    (h₁ : ∀ κ l, w ^ 2 * ‖Dfw (a : ℂ) 1 κ (A l) x‖ ≤ ϱ)
    (hd : ∀ d ∈ currentStarDiffs μ, w ^ 2 * ‖Dfw (a : ℂ) 1 d.1 (A d.2.1) (ofs x d.2.2) -
      Dfw (a : ℂ) 1 d.1 (A d.2.1) x‖ ≤ (a / w) ^ β * ϱ)
    {g : Fin 4 → 𝔤c} {H : Fin 4 → Fin 4 → 𝔤c} (hg : ∀ κ, (g κ : Mat) = (w : ℂ) • A κ x)
    (hH : ∀ κ l, (H κ l : Mat) = (w : ℂ) ^ 2 • Dfw (a : ℂ) 1 κ (A l) x) :
    ‖(w : ℂ) ^ 3 • currentRemainder (a : ℂ) hG 1 A μ x -
        Complex.weightedCubic (affineCurrentRemainder hG μ) g H‖ ≤
      18 * (512 * N) * ((a / w) ^ β + a / w) * ϱ ^ 2 := by
  have hw : 0 < w := by linarith
  have hna : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hϱ₀ : 0 ≤ ϱ := le_trans (by positivity) (h₁ 0 0)
  have hN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hϱ₁ : ϱ ≤ 1 / (72 * Real.sqrt N) := by
    refine hϱ.trans ?_
    rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
    linarith
  -- Step 2: the form and its affine part
  have h₂ := pow_three_mul_norm_currentRemainder_sub_affinePart_le hG hn
    (Complex.ofReal_ne_zero.2 ha.ne') hA hβ (by rwa [hna]) hϱ₁ h₀ h₁ (by rwa [hna])
  rw [hna] at h₂
  -- Step 1: the affine part and the cubic part
  have hgσ : ‖g‖ ≤ ϱ := (pi_norm_le_iff_of_nonneg hϱ₀).2 fun κ ↦ by
    rw [← Submodule.norm_coe, hg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hw.le]
    simpa [ofs_zero] using h₀ _ (mem_currentStar_zero κ μ)
  have hHσ : ‖H‖ ≤ ϱ := (pi_norm_le_iff_of_nonneg hϱ₀).2 fun κ ↦
    (pi_norm_le_iff_of_nonneg hϱ₀).2 fun l ↦ by
      rw [← Submodule.norm_coe, hH, norm_smul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hw.le]
      exact h₁ κ l
  have h₁' := norm_pow_three_smul_currentRemainder_affinePart_sub_weightedCubic_le hG hn ha
    (by linarith) hg hH hgσ hHσ hϱ (μ := μ)
  have e : (w : ℂ) ^ 3 • currentRemainder (a : ℂ) hG 1 A μ x -
      Complex.weightedCubic (affineCurrentRemainder hG μ) g H =
      (w : ℂ) ^ 3 • (currentRemainder (a : ℂ) hG 1 A μ x -
        currentRemainder (a : ℂ) hG 1 (affinePart (a : ℂ) A x) μ x) +
      ((w : ℂ) ^ 3 • currentRemainder (a : ℂ) hG 1 (affinePart (a : ℂ) A x) μ x -
        Complex.weightedCubic (affineCurrentRemainder hG μ) g H) := by
    rw [smul_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw.le]
  linarith

/-- **The remainder of the current is its cubic part** (Supplement `S-lem:two-lattice-current`
(iii), Steps 1 and 2): let a form `𝐁` on a lattice of the spacing `a`, with `2a ≤ w`, have values
in `𝔤^c` within the `ℓ^∞`-distance `2` of `x`, and in the units of `w` the values at most `ϱ` on the
star of the bond `(μ, x)`, the first differences at most `ϱ` at `x`, and the first differences on
the star within `(a/w)^β ϱ` of those at `x`; let `ĝ = w g_x(𝐁)`, `Ĝ = w² G_x(𝐁)` be its data at
`x`.  If `ϱ ≤ c₆/12`, then `‖w³ 𝐅(1, 𝐁)(μ, x) - 𝐅_μ(ĝ, Ĝ)‖ ≤ 18 C₈ ((a/w)^β + a/w) ϱ²`,
`C₈ = 512N`. -/
theorem norm_pow_three_smul_currentRemainder_sub_weightedCubic_le [NeZero N] (hn : 2 < n)
    {a w ϱ β : ℝ} (ha : 0 < a) (haw : 2 * a ≤ w) (hβ : 0 ≤ β) {A : Form1 N n} {x : Site n}
    (hA : ∀ κ (z : Fin 4 → ℤ), (∀ i, |z i| ≤ 2) → A κ (ofs x z) ∈ G.lieC) {μ : Fin 4}
    (hϱ : ϱ ≤ 1 / (48 * Real.sqrt N) / 12)
    (h₀ : ∀ b ∈ currentStar μ, w * ‖A b.1 (ofs x b.2)‖ ≤ ϱ)
    (h₁ : ∀ κ l, w ^ 2 * ‖Dfw (a : ℂ) 1 κ (A l) x‖ ≤ ϱ)
    (hd : ∀ d ∈ currentStarDiffs μ, w ^ 2 * ‖Dfw (a : ℂ) 1 d.1 (A d.2.1) (ofs x d.2.2) -
      Dfw (a : ℂ) 1 d.1 (A d.2.1) x‖ ≤ (a / w) ^ β * ϱ)
    {g : Fin 4 → 𝔤c} {H : Fin 4 → Fin 4 → 𝔤c} (hg : ∀ κ, (g κ : Mat) = (w : ℂ) • A κ x)
    (hH : ∀ κ l, (H κ l : Mat) = (w : ℂ) ^ 2 • Dfw (a : ℂ) 1 κ (A l) x) :
    ‖(w : ℂ) ^ 3 • currentRemainder (a : ℂ) hG 1 A μ x -
        Complex.weightedCubic (affineCurrentRemainder hG μ) g H‖ ≤
      18 * (512 * N) * ((a / w) ^ β + a / w) * ϱ ^ 2 := by
  obtain ⟨A', hA', hAA'⟩ := exists_forall_mem_lieC_eq hG hA
  have hstar : ∀ b ∈ currentStar μ, A' b.1 (ofs x b.2) = A b.1 (ofs x b.2) := fun b hb ↦
    hAA' _ _ fun i ↦ (currentStar_subset_offsetBox μ hb i).trans one_le_two
  have hD := Dfw_one_ofs_congr hAA' (a := (a : ℂ))
  have hx : ofs x 0 = x := ofs_zero x
  have hD₀ (κ l : Fin 4) : Dfw (a : ℂ) 1 κ (A' l) x = Dfw (a : ℂ) 1 κ (A l) x := by
    simpa only [hx] using hD κ l (z := 0) fun _ ↦ by simp
  have hv₀ (κ : Fin 4) : A' κ x = A κ x := by
    simpa only [hx] using hAA' κ 0 fun _ ↦ by simp
  rw [← currentRemainder_one_congr_currentStar hG (Complex.ofReal_ne_zero.2 ha.ne') hstar]
  refine norm_pow_three_smul_currentRemainder_sub_weightedCubic_le_of_forall hG hn ha haw hβ hA'
    hϱ (fun b hb ↦ by rw [hstar b hb]; exact h₀ b hb) (fun κ l ↦ by rw [hD₀]; exact h₁ κ l)
    (fun d hd' ↦ ?_) (fun κ ↦ by rw [hv₀]; exact hg κ) (fun κ l ↦ by rw [hD₀]; exact hH κ l)
  rw [hD₀, hD _ _ (abs_le_one_of_mem_currentStarDiffs d hd')]
  exact hd d hd'

/-! ### Step 3: two lattices -/

/-- **The remainders of the current of two forms on two lattices** (Supplement
`S-lem:two-lattice-current` (iii), Step 3): for two forms with the hypotheses of
`norm_pow_three_smul_currentRemainder_sub_weightedCubic_le` at the bonds `(μ, x)` and `(μ, x')` of
two lattices of the spacings `a, a'`, in the units of a common `w`, the remainders differ by the
two errors of Steps 1 and 2 and the Lipschitz bound of `𝐅_μ` at their data. -/
theorem norm_pow_three_smul_currentRemainder_sub_currentRemainder_le [NeZero N] {n' : ℕ}
    [NeZero n'] (hn : 2 < n) (hn' : 2 < n') {a a' w ϱ β : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (haw : 2 * a ≤ w) (haw' : 2 * a' ≤ w) (hβ : 0 ≤ β) (hϱ : ϱ ≤ 1 / (48 * Real.sqrt N) / 12)
    {A : Form1 N n} {A' : Form1 N n'} {x : Site n} {x' : Site n'}
    (hA : ∀ κ (z : Fin 4 → ℤ), (∀ i, |z i| ≤ 2) → A κ (ofs x z) ∈ G.lieC)
    (hA' : ∀ κ (z : Fin 4 → ℤ), (∀ i, |z i| ≤ 2) → A' κ (ofs x' z) ∈ G.lieC) {μ : Fin 4}
    (h₀ : ∀ b ∈ currentStar μ, w * ‖A b.1 (ofs x b.2)‖ ≤ ϱ)
    (h₁ : ∀ κ l, w ^ 2 * ‖Dfw (a : ℂ) 1 κ (A l) x‖ ≤ ϱ)
    (hd : ∀ d ∈ currentStarDiffs μ, w ^ 2 * ‖Dfw (a : ℂ) 1 d.1 (A d.2.1) (ofs x d.2.2) -
      Dfw (a : ℂ) 1 d.1 (A d.2.1) x‖ ≤ (a / w) ^ β * ϱ)
    (h₀' : ∀ b ∈ currentStar μ, w * ‖A' b.1 (ofs x' b.2)‖ ≤ ϱ)
    (h₁' : ∀ κ l, w ^ 2 * ‖Dfw (a' : ℂ) 1 κ (A' l) x'‖ ≤ ϱ)
    (hd' : ∀ d ∈ currentStarDiffs μ, w ^ 2 * ‖Dfw (a' : ℂ) 1 d.1 (A' d.2.1) (ofs x' d.2.2) -
      Dfw (a' : ℂ) 1 d.1 (A' d.2.1) x'‖ ≤ (a' / w) ^ β * ϱ)
    {g g' : Fin 4 → 𝔤c} {H H' : Fin 4 → Fin 4 → 𝔤c} (hg : ∀ κ, (g κ : Mat) = (w : ℂ) • A κ x)
    (hH : ∀ κ l, (H κ l : Mat) = (w : ℂ) ^ 2 • Dfw (a : ℂ) 1 κ (A l) x)
    (hg' : ∀ κ, (g' κ : Mat) = (w : ℂ) • A' κ x')
    (hH' : ∀ κ l, (H' κ l : Mat) = (w : ℂ) ^ 2 • Dfw (a' : ℂ) 1 κ (A' l) x') :
    w ^ 3 * ‖currentRemainder (a : ℂ) hG 1 A μ x - currentRemainder (a' : ℂ) hG 1 A' μ x'‖ ≤
      18 * (512 * N) * ((a / w) ^ β + a / w + ((a' / w) ^ β + a' / w)) * ϱ ^ 2 +
        2304 * N * (48 * Real.sqrt N) *
          ((‖g‖ + ‖g'‖) ^ 2 * ‖g - g'‖ + ‖H‖ * ‖g - g'‖ + ‖g'‖ * ‖H - H'‖) := by
  have hw : 0 < w := by linarith
  have e₁ := norm_pow_three_smul_currentRemainder_sub_weightedCubic_le hG hn ha haw hβ hA hϱ h₀
    h₁ hd hg hH
  have e₂ := norm_pow_three_smul_currentRemainder_sub_weightedCubic_le hG hn' ha' haw' hβ hA' hϱ
    h₀' h₁' hd' hg' hH'
  have e₃ := norm_weightedCubic_affineCurrentRemainder_sub_le hG μ g g' H H'
  have e : (w : ℂ) ^ 3 • (currentRemainder (a : ℂ) hG 1 A μ x -
      currentRemainder (a' : ℂ) hG 1 A' μ x') =
      ((w : ℂ) ^ 3 • currentRemainder (a : ℂ) hG 1 A μ x -
        Complex.weightedCubic (affineCurrentRemainder hG μ) g H) -
      ((w : ℂ) ^ 3 • currentRemainder (a' : ℂ) hG 1 A' μ x' -
        Complex.weightedCubic (affineCurrentRemainder hG μ) g' H') +
      (Complex.weightedCubic (affineCurrentRemainder hG μ) g H -
        Complex.weightedCubic (affineCurrentRemainder hG μ) g' H') := by
    rw [smul_sub]
    abel
  have h := congrArg norm e
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw.le] at h
  rw [h]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  linarith

/-- **Step 3 with nearby data** (Supplement `S-lem:two-lattice-current` (iii), Step 3): if, in
addition, `a/w` and `a'/w` are at most `q ≤ 1`, the data are at most `ϱ ≤ 1`, and the data of the
two forms differ by at most `D q ϱ` and `D q^β ϱ`, `0 ≤ β ≤ 1`, then
`w³ ‖𝐅(1, 𝐁)(μ, x) - 𝐅(1, 𝐁')(μ, x')‖ ≤ (72 C₈ + 6 · 2304 N · 48√N · D) q^β ϱ²`. -/
theorem pow_three_mul_norm_currentRemainder_sub_currentRemainder_le_of_data [NeZero N] {n' : ℕ}
    [NeZero n'] (hn : 2 < n) (hn' : 2 < n') {a a' w ϱ β q D : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (haw : 2 * a ≤ w) (haw' : 2 * a' ≤ w) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hϱ₁ : ϱ ≤ 1)
    (hϱ : ϱ ≤ 1 / (48 * Real.sqrt N) / 12) (hq : a / w ≤ q) (hq' : a' / w ≤ q) (hq₁ : q ≤ 1)
    (hD : 0 ≤ D) {A : Form1 N n} {A' : Form1 N n'} {x : Site n} {x' : Site n'}
    (hA : ∀ κ (z : Fin 4 → ℤ), (∀ i, |z i| ≤ 2) → A κ (ofs x z) ∈ G.lieC)
    (hA' : ∀ κ (z : Fin 4 → ℤ), (∀ i, |z i| ≤ 2) → A' κ (ofs x' z) ∈ G.lieC) {μ : Fin 4}
    (h₀ : ∀ b ∈ currentStar μ, w * ‖A b.1 (ofs x b.2)‖ ≤ ϱ)
    (h₁ : ∀ κ l, w ^ 2 * ‖Dfw (a : ℂ) 1 κ (A l) x‖ ≤ ϱ)
    (hd : ∀ d ∈ currentStarDiffs μ, w ^ 2 * ‖Dfw (a : ℂ) 1 d.1 (A d.2.1) (ofs x d.2.2) -
      Dfw (a : ℂ) 1 d.1 (A d.2.1) x‖ ≤ (a / w) ^ β * ϱ)
    (h₀' : ∀ b ∈ currentStar μ, w * ‖A' b.1 (ofs x' b.2)‖ ≤ ϱ)
    (h₁' : ∀ κ l, w ^ 2 * ‖Dfw (a' : ℂ) 1 κ (A' l) x'‖ ≤ ϱ)
    (hd' : ∀ d ∈ currentStarDiffs μ, w ^ 2 * ‖Dfw (a' : ℂ) 1 d.1 (A' d.2.1) (ofs x' d.2.2) -
      Dfw (a' : ℂ) 1 d.1 (A' d.2.1) x'‖ ≤ (a' / w) ^ β * ϱ)
    {g g' : Fin 4 → 𝔤c} {H H' : Fin 4 → Fin 4 → 𝔤c} (hg : ∀ κ, (g κ : Mat) = (w : ℂ) • A κ x)
    (hH : ∀ κ l, (H κ l : Mat) = (w : ℂ) ^ 2 • Dfw (a : ℂ) 1 κ (A l) x)
    (hg' : ∀ κ, (g' κ : Mat) = (w : ℂ) • A' κ x')
    (hH' : ∀ κ l, (H' κ l : Mat) = (w : ℂ) ^ 2 • Dfw (a' : ℂ) 1 κ (A' l) x')
    (hgg : ‖g - g'‖ ≤ D * q * ϱ) (hHH : ‖H - H'‖ ≤ D * q ^ β * ϱ) :
    w ^ 3 * ‖currentRemainder (a : ℂ) hG 1 A μ x - currentRemainder (a' : ℂ) hG 1 A' μ x'‖ ≤
      (72 * (512 * N) + 6 * (2304 * N * (48 * Real.sqrt N)) * D) * q ^ β * ϱ ^ 2 := by
  have hw : 0 < w := by linarith
  have hϱ₀ : 0 ≤ ϱ := le_trans (by positivity) (h₁ 0 0)
  have hq₀ : 0 ≤ q := (div_nonneg ha.le hw.le).trans hq
  have hqβ : q ≤ q ^ β := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' hq₀ hq₁ hβ hβ₁
  have hle (r : ℝ) (hr₀ : 0 ≤ r) (hr : r ≤ q) : r ^ β + r ≤ 2 * q ^ β := by
    have := Real.rpow_le_rpow hr₀ hr hβ
    linarith
  have hgn : ‖g‖ ≤ ϱ := (pi_norm_le_iff_of_nonneg hϱ₀).2 fun κ ↦ by
    rw [← Submodule.norm_coe, hg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hw.le]
    simpa [ofs_zero] using h₀ _ (mem_currentStar_zero κ μ)
  have hgn' : ‖g'‖ ≤ ϱ := (pi_norm_le_iff_of_nonneg hϱ₀).2 fun κ ↦ by
    rw [← Submodule.norm_coe, hg', norm_smul, Complex.norm_real, Real.norm_of_nonneg hw.le]
    simpa [ofs_zero] using h₀' _ (mem_currentStar_zero κ μ)
  have hHn : ‖H‖ ≤ ϱ := (pi_norm_le_iff_of_nonneg hϱ₀).2 fun κ ↦
    (pi_norm_le_iff_of_nonneg hϱ₀).2 fun l ↦ by
      rw [← Submodule.norm_coe, hH, norm_smul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hw.le]
      exact h₁ κ l
  refine (norm_pow_three_smul_currentRemainder_sub_currentRemainder_le hG hn hn' ha ha' haw haw'
    hβ hϱ hA hA' h₀ h₁ hd h₀' h₁' hd' hg hH hg' hH').trans ?_
  have h₁ := hle _ (div_nonneg ha.le hw.le) hq
  have h₂ := hle _ (div_nonneg ha'.le hw.le) hq'
  have hlip : (‖g‖ + ‖g'‖) ^ 2 * ‖g - g'‖ + ‖H‖ * ‖g - g'‖ + ‖g'‖ * ‖H - H'‖ ≤
      6 * D * q ^ β * ϱ ^ 2 := by
    have hs : (‖g‖ + ‖g'‖) ^ 2 ≤ 4 * ϱ := by nlinarith [norm_nonneg g, norm_nonneg g']
    have hgg' : ‖g - g'‖ ≤ D * q ^ β * ϱ := hgg.trans (by gcongr)
    calc _ ≤ 4 * ϱ * (D * q ^ β * ϱ) + ϱ * (D * q ^ β * ϱ) + ϱ * (D * q ^ β * ϱ) := by
          gcongr
      _ = _ := by ring
  calc _ ≤ 18 * (512 * N) * (4 * q ^ β) * ϱ ^ 2 +
        2304 * N * (48 * Real.sqrt N) * (6 * D * q ^ β * ϱ ^ 2) := by
        gcongr
        linarith
    _ = _ := by ring

end CoreLean.WilsonLoop
