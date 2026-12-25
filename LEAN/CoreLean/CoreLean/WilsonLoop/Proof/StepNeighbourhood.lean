module

public import CoreLean.WilsonLoop.Core.PairSpace
public import CoreLean.WilsonLoop.Core.OuterVariables

/-!
# The neighbourhoods of the real configurations of a step — [WL] `eq:space-of-step`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `def:dressed-loop`(iii))
bounds the insertions of a dressed loop of the step `n` on the *space of the step*, which contains,
around every real configuration `U` of the step, the open set `𝒮_n(U)` of the pairs
`(e^{iα}U, 𝐉)`, `α` and `𝐉` fields on the fine bonds with values in `𝔤^c`, with
(`eq:space-of-step`)

`|α(b)| < 𝖺_n L^{-n}`, `|(δ_e α)(b)| < 𝖺_n L^{-2n}`, `|(e^{iα}U)(∂p) - 1| < c_F 𝖺_n L^{-2n}`,
`𝐉 = D^*_U K + D_U ψ + 𝗉` with the five numbers of `(K, ψ, 𝗉)` at the scale `n` less than `𝖺_n`,

the radius `𝖺_n = ½ c_𝖿 min(α_{0,n}, α_{1,n})` (`eq:step-radius`).  These are the sets on which
the estimates of Schwarz of `sec:new-deviation` and `sec:carried-complex` are made.  [WL] says that
they are the explicit conditions (E3), (E1), (E4) of Core `def:evaluation-pairs` on the top layer,
with the radius `𝖺_n`, and the real configurations of the step `k` of a term are the trivial
configuration, the backgrounds of the term on its support, and their transforms by gauge
transformations with values in `G`.

## Main definitions

* `CoreLean.WilsonLoop.IsStepNbhdRep G S β_d c_F n a U q A'`: the conditions `eq:space-of-step` at
  the scale `n` and the radius `a` on the bonds of a set `X`, for the pair `q` with the form `A'`
  (`α = a₀ A'`) about the configuration `U`.
* `CoreLean.WilsonLoop.stepNbhd G S β_d c_F n a U X`: the set `𝒮_n(U)|_X` of `eq:space-of-step`
  with the radius `a` in the place of `𝖺_n`.
* `CoreLean.WilsonLoop.stepRadius c_𝖿 α₀ α₁`: the radius `𝖺_n = ½ c_𝖿 min(α_{0,n}, α_{1,n})` of
  `eq:step-radius`.
* `CoreTerm.realPoints`: the real configurations of the step of a term, with their outer
  variables; `CoreTerm.stepNbhdPoints`: the pairs of the sets `𝒮_k(U)` about them.

## Main statements

* `CoreLean.WilsonLoop.stepNbhd_subset_of_le`: **[WL] `lem:space-inclusion`(i)**,
  `𝒮_k(U) ⊂ 𝒮_j(U)` for `j ≤ k` when the radii satisfy `𝖺_k L^{-k} ≤ 𝖺_j L^{-j}`.
* `CoreLean.WilsonLoop.stepRadius_le_mul`: the radii inherit `𝖺_n ≤ ϰ 𝖺_{n'}` from
  `α_{i,n} ≤ ϰ α_{i,n'}` ([WL] `sec:carried-complex`(d)).
* `CoreLean.WilsonLoop.trivial_mem_stepNbhd`, `CoreLean.WilsonLoop.PairOn.restrict_mem_stepNbhd`,
  `CoreLean.WilsonLoop.stepNbhd_mono`: the trivial pair lies in `𝒮_n(1)`, the sets restrict to
  smaller sets of sites and grow with the radius.

## Implementation notes

* **The conventions of the Core's explicit conditions.**  The conditions are written as the
  top-layer conditions of `IsLayerPairRep` (Core (E1), (E3), (E4)), with strict inequalities: the
  configuration is `𝐔 = e^{i a₀ A'} U` with the fine spacing `a₀` and a form `A'`, so that
  `α = a₀ A'` and `|α(b)| < 𝖺_n a₀/a_n` reads `a_n ‖A'(b)‖ < 𝖺_n`; the covariant difference of
  `α` is `a₀²` times the forward difference `Dfw` of `A'`, and `|(δ_e α)(b)| < 𝖺_n (a₀/a_n)²` reads
  `a_n² ‖D_{U,μ} A'_ν(x)‖ < 𝖺_n`; the plaquettes are measured by the Hilbert–Schmidt norm `hs` and
  the forms by operator norms, as in `IsLayerPairRep`.
* **The covariant differences** are those `δ_{e_μ}` of the forward directions, at the bonds `b`
  of the plaquettes `p_{μν}(x)` in `X` (both orientations).  For a configuration `U` with values in
  `G` the difference in the backward direction at `b` is the conjugate by `U` of the forward one
  at `b - e`, and the norms are invariant under that conjugation, so that the conditions agree
  with [WL]'s.
* **The second entry** is of a size `γ ∈ [0, 𝖺_n)` in divergence form at the scale `n`
  (`HasDivergenceSize`): the five numbers are less than `𝖺_n`.
* The configuration `U` is any configuration on the torus; [WL] takes the real configurations of
  the step.

## References

* [WL] `def:dressed-loop`(iii), `eq:step-radius`, `eq:space-of-step`, `sec:carried-complex`,
  `lem:space-inclusion`.
* Core `def:evaluation-pairs` (E1), (E3), (E4), `def:local-divergence-form`.
-/

@[expose] public section

open Finset Matrix Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The radius of the step -/

/-- **The radius of the step** `𝖺_n = ½ c_𝖿 min(α_{0,n}, α_{1,n})` ([WL] `eq:step-radius`), for the
constant `c_𝖿` and the numbers `α_{0,n}`, `α_{1,n}` of the regular terms of the step. -/
def stepRadius (cf α₀ α₁ : ℝ) : ℝ := cf / 2 * min α₀ α₁

/-- The radius of the step is nonnegative for `c_𝖿 ≥ 0` and nonnegative numbers `α_{i,n}`. -/
theorem stepRadius_nonneg {cf α₀ α₁ : ℝ} (hcf : 0 ≤ cf) (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁) :
    0 ≤ stepRadius cf α₀ α₁ :=
  mul_nonneg (by positivity) (le_min h₀ h₁)

/-- The radius of the step is positive for `c_𝖿 > 0` and positive numbers `α_{i,n}`. -/
theorem stepRadius_pos {cf α₀ α₁ : ℝ} (hcf : 0 < cf) (h₀ : 0 < α₀) (h₁ : 0 < α₁) :
    0 < stepRadius cf α₀ α₁ :=
  mul_pos (by positivity) (lt_min h₀ h₁)

/-- **The radii of two steps** ([WL] `sec:carried-complex`(d)): if `α_{i,n} ≤ ϰ α_{i,n'}` for
`i = 0, 1` (`eq:tube-two-eight`, with `ϰ = ϰ_{n-n'}`), then `𝖺_n ≤ ϰ 𝖺_{n'}`. -/
theorem stepRadius_le_mul {cf α₀ α₁ α₀' α₁' ϰ : ℝ} (hcf : 0 ≤ cf) (hϰ : 0 ≤ ϰ)
    (h₀ : α₀ ≤ ϰ * α₀') (h₁ : α₁ ≤ ϰ * α₁') :
    stepRadius cf α₀ α₁ ≤ ϰ * stepRadius cf α₀' α₁' := by
  unfold stepRadius
  rw [mul_left_comm, mul_min_of_nonneg _ _ hϰ]
  exact mul_le_mul_of_nonneg_left (min_le_min h₀ h₁) (by positivity)

/-! ### The neighbourhoods `𝒮_n(U)` -/

variable (G : GaugeGroup N) (S : Scales)

/-- **The conditions `eq:space-of-step`** ([WL] `def:dressed-loop`(iii)) on a pair `q = (𝐔, 𝐉)` on
the bonds of `X`, at the scale `n`, the radius `a` (the radius `𝖺_n` of the step) and the constant
`c_F`, about the configuration `U`, with the form `A'` (`α = a₀ A'`) and the Hölder exponent `β_d`
of the second entries:

* `𝐔 = e^{i a₀ A'} U` on the bonds of `X`, `A'` with values in `𝔤^c`;
* `a_n ‖A'(b)‖ < a` on the bonds of `X` (`|α(b)| < 𝖺_n L^{-n}`);
* `a_n² ‖D_{U,μ} A'_ν(x)‖ < a` at the plaquettes in `X` (`|(δ_e α)(b)| < 𝖺_n L^{-2n}`);
* `|𝐔(∂p) - 1| < c_F a (a₀/a_n)²` at the plaquettes `p_{μν}(x)`, `μ ≠ ν`, in `X`;
* `𝐉` has its values in `𝔤^c` and is of a size `γ < a` in divergence form at the scale `n` on
  `X` with respect to `U` (the five numbers less than `𝖺_n`). -/
structure IsStepNbhdRep (βd cF : ℝ) (n : ℕ) (a : ℝ) {X : Finset (Site S.size)}
    (U : Config N S.size) (q : PairOn N X) (A' : Form1 N S.size) : Prop where
  /-- `𝐔 = e^{i a₀ A'} U` on the bonds of `X`. -/
  eq : ∀ b, q.U b = expU ((I * S.spacing 0) • A' b.1.1 b.1.2) * U b.1.1 b.1.2
  /-- `A'` has its values in `𝔤^c` on the bonds of `X`. -/
  form_mem : ∀ b ∈ bondsIn X, A' b.1 b.2 ∈ G.lieC
  /-- `|α(b)| < 𝖺_n L^{-n}`: `a_n ‖A'(b)‖ < a` on the bonds of `X`. -/
  form_lt : ∀ b ∈ bondsIn X, S.spacing n * ‖A' b.1 b.2‖ < a
  /-- `|(δ_e α)(b)| < 𝖺_n L^{-2n}`: `a_n² ‖D_{U,μ} A'_ν(x)‖ < a` at the plaquettes in `X`. -/
  grad_lt : ∀ x μ ν, plaqCorners x μ ν ⊆ X →
    S.spacing n ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (A' ν) x‖ < a
  /-- `|𝐔(∂p) - 1| < c_F 𝖺_n L^{-2n}` at the plaquettes `p_{μν}(x)`, `μ ≠ ν`, in `X`. -/
  plaq_lt : ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
    hs (((plaq q.toConfig μ ν x : GLN) : Mat) - 1) < cF * a * (S.spacing 0 / S.spacing n) ^ 2
  /-- `𝐉` has its values in `𝔤^c` on the bonds of `X`. -/
  J_mem : ∀ b, q.J b ∈ G.lieC
  /-- `𝐉 = D^*_U K + D_U ψ + 𝗉` at the interior bonds of `X`, with the five numbers less than
  `a`. -/
  size : ∃ γ, 0 ≤ γ ∧ γ < a ∧ HasDivergenceSize G S U X n βd γ q.J

/-- **The set `𝒮_n(U)|_X`** ([WL] `eq:space-of-step`): the pairs on the bonds of `X` which satisfy
the conditions `eq:space-of-step` at the scale `n` with the radius `a` about the configuration `U`
(`IsStepNbhdRep`) for some form `A'`. -/
def stepNbhd (βd cF : ℝ) (n : ℕ) (a : ℝ) (U : Config N S.size) (X : Finset (Site S.size)) :
    Set (PairOn N X) :=
  {q | ∃ A', IsStepNbhdRep G S βd cF n a U q A'}

variable {G S} {βd cF : ℝ} {n : ℕ} {a a' : ℝ} {U : Config N S.size} {X Y : Finset (Site S.size)}
  {q : PairOn N X} {A' : Form1 N S.size}

@[simp]
theorem mem_stepNbhd :
    q ∈ stepNbhd G S βd cF n a U X ↔ ∃ A', IsStepNbhdRep G S βd cF n a U q A' :=
  Iff.rfl

namespace IsStepNbhdRep

/-- **The conditions grow with the radius.** -/
theorem mono (h : IsStepNbhdRep G S βd cF n a U q A') (ha : a ≤ a') (hcF : 0 ≤ cF) :
    IsStepNbhdRep G S βd cF n a' U q A' where
  eq := h.eq
  form_mem := h.form_mem
  form_lt b hb := (h.form_lt b hb).trans_le ha
  grad_lt x μ ν hp := (h.grad_lt x μ ν hp).trans_le ha
  plaq_lt x μ ν hμν hp := (h.plaq_lt x μ ν hμν hp).trans_le <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hcF) (sq_nonneg _)
  J_mem := h.J_mem
  size := let ⟨γ, hγ, hγa, hJ⟩ := h.size; ⟨γ, hγ, hγa.trans_le ha, hJ⟩

/-- **Restriction** ([WL] `def:dressed-loop`(iii): `𝒮_n(U)|_X` is defined by the conditions on the
bonds of `X`): the restriction to `Y ⊆ X` of a pair with its form satisfies the conditions on
`Y`. -/
theorem restrict (h : IsStepNbhdRep G S βd cF n a U q A') (hY : Y ⊆ X) :
    IsStepNbhdRep G S βd cF n a U (q.restrict hY) A' where
  eq b := by rw [PairOn.restrict_U, h.eq]
  form_mem b hb := h.form_mem b (bondsIn_mono hY hb)
  form_lt b hb := h.form_lt b (bondsIn_mono hY hb)
  grad_lt x μ ν hp := h.grad_lt x μ ν (hp.trans hY)
  plaq_lt x μ ν hμν hp := by
    rw [plaq_congr_of_bondsIn (PairOn.toConfig_restrict hY q) hp]
    exact h.plaq_lt x μ ν hμν (hp.trans hY)
  J_mem b := h.J_mem _
  size := let ⟨γ, hγ, hγa, hJ⟩ := h.size; ⟨γ, hγ, hγa, hJ.restrict hY⟩

/-- **[WL] `lem:space-inclusion`(i), for one representative**: the conditions at the scale `k` with
the radius `a'` imply those at a scale `j ≤ k` with the radius `a`, when
`a' a₀/a_k ≤ a a₀/a_j` (in the units of the fine lattice, `𝖺_k L^{-k} ≤ 𝖺_j L^{-j}`).  The powers
`L^{-2n}` of the differences and of the plaquettes and the factor `(a_j/a_k)²` of the five numbers
of the second entry (`HasDivergenceSize.of_scale_le`) are smaller still. -/
theorem of_scale_le {j k : ℕ} (h : IsStepNbhdRep G S βd cF k a' U q A') (hjk : j ≤ k)
    (ha' : 0 ≤ a') (hβ : 0 ≤ βd) (hcF : 0 ≤ cF)
    (ha : a' * (S.spacing 0 / S.spacing k) ≤ a * (S.spacing 0 / S.spacing j)) :
    IsStepNbhdRep G S βd cF j a U q A' := by
  have hj := S.spacing_pos j
  have hk := S.spacing_pos k
  have h0 := S.spacing_pos 0
  -- the ratio `r = a_j/a_k ∈ (0, 1]`, and `r a' ≤ a`
  set r := S.spacing j / S.spacing k with hr
  have hr₀ : 0 < r := div_pos hj hk
  have hr₁ : r ≤ 1 := (div_le_one hk).2 (S.spacing_monotone hjk)
  have hra : r * a' ≤ a := by
    have h2 := ha
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hk hj] at h2
    rw [hr, div_mul_eq_mul_div, div_le_iff₀ hk]
    refine le_of_mul_le_mul_right ?_ h0
    calc S.spacing j * a' * S.spacing 0 = a' * S.spacing 0 * S.spacing j := by ring
      _ ≤ a * S.spacing 0 * S.spacing k := h2
      _ = a * S.spacing k * S.spacing 0 := by ring
  have hrr : r * r * a' ≤ a :=
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hr₀.le hr₁) ha').trans hra
  have ha₀ : 0 ≤ a := (mul_nonneg hr₀.le ha').trans hra
  refine
    { eq := h.eq
      form_mem := h.form_mem
      form_lt := fun b hb ↦ ?_
      grad_lt := fun x μ ν hp ↦ ?_
      plaq_lt := fun x μ ν hμν hp ↦ ?_
      J_mem := h.J_mem
      size := ?_ }
  · have hsp : S.spacing j = r * S.spacing k := by rw [hr, div_mul_cancel₀ _ hk.ne']
    calc S.spacing j * ‖A' b.1 b.2‖ = r * (S.spacing k * ‖A' b.1 b.2‖) := by rw [hsp, mul_assoc]
      _ < r * a' := mul_lt_mul_of_pos_left (h.form_lt b hb) hr₀
      _ ≤ a := hra
  · have hsp : S.spacing j ^ 2 = r * r * S.spacing k ^ 2 := by
      rw [hr]
      field_simp
    calc S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (A' ν) x‖ =
          r * r * (S.spacing k ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (A' ν) x‖) := by
          rw [hsp, mul_assoc]
      _ < r * r * a' := mul_lt_mul_of_pos_left (h.grad_lt x μ ν hp) (by positivity)
      _ ≤ a := hrr
  · refine (h.plaq_lt x μ ν hμν hp).trans_le ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hcF
    have hq : S.spacing 0 / S.spacing k ≤ S.spacing 0 / S.spacing j :=
      div_le_div_of_nonneg_left h0.le hj (S.spacing_monotone hjk)
    rw [sq, sq, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul ha hq (div_nonneg h0.le hk.le) (mul_nonneg ha₀ (div_nonneg h0.le hj.le))
  · obtain ⟨γ, hγ, hγa, hJ⟩ := h.size
    refine ⟨(S.spacing j / S.spacing k) ^ 2 * γ, by positivity, ?_,
      hJ.of_scale_le hjk hγ hβ⟩
    rw [← hr, sq]
    calc r * r * γ ≤ r * γ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr₀.le hr₁) hγ
      _ < r * a' := mul_lt_mul_of_pos_left hγa hr₀
      _ ≤ a := hra

end IsStepNbhdRep

/-- **The sets `𝒮_n(U)|_X` grow with the radius.** -/
theorem stepNbhd_mono (ha : a ≤ a') (hcF : 0 ≤ cF) :
    stepNbhd G S βd cF n a U X ⊆ stepNbhd G S βd cF n a' U X :=
  fun _ ⟨A', h⟩ ↦ ⟨A', h.mono ha hcF⟩

/-- **The restriction of a pair of `𝒮_n(U)|_X` lies in `𝒮_n(U)|_Y`**, for `Y ⊆ X`. -/
theorem PairOn.restrict_mem_stepNbhd (hq : q ∈ stepNbhd G S βd cF n a U X) (hY : Y ⊆ X) :
    q.restrict hY ∈ stepNbhd G S βd cF n a U Y :=
  let ⟨A', h⟩ := hq
  ⟨A', h.restrict hY⟩

/-- **[WL] `lem:space-inclusion`(i)**: `𝒮_k(U) ⊂ 𝒮_j(U)` for `j ≤ k`, when the radii satisfy
`𝖺_k L^{-k} ≤ 𝖺_j L^{-j}` (written `a' a₀/a_k ≤ a a₀/a_j`).  [WL] obtains the inequality of the
radii from `𝖺_k ≤ ϰ_{k-j} 𝖺_j` (`stepRadius_le_mul`) and `ϰ_m L^{-m} ≤ 1/20`
(`eq:carried-blocking-condition`). -/
theorem stepNbhd_subset_of_le {j k : ℕ} (hjk : j ≤ k) (ha' : 0 ≤ a') (hβ : 0 ≤ βd)
    (hcF : 0 ≤ cF) (ha : a' * (S.spacing 0 / S.spacing k) ≤ a * (S.spacing 0 / S.spacing j)) :
    stepNbhd G S βd cF k a' U X ⊆ stepNbhd G S βd cF j a U X :=
  fun _ ⟨A', h⟩ ↦ ⟨A', h.of_scale_le hjk ha' hβ hcF ha⟩

/-- **The trivial pair lies in `𝒮_n(1)`** ([WL] `def:dressed-loop`(iii): the reference data is a
point of the space of the step), for a positive radius and `c_F > 0`: the form is `A' = 0`, the
plaquettes of `1` are `1`, and the second entry `0` is of the size `0`. -/
theorem isStepNbhdRep_trivial (ha : 0 < a) (hcF : 0 < cF) :
    IsStepNbhdRep G S βd cF n a (1 : Config N S.size) (PairOn.trivial : PairOn N X) 0 where
  eq b := by ext1; simp
  form_mem _ _ := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  form_lt _ _ := by simpa using ha
  grad_lt _ _ _ _ := by simpa [Dfw, Ad] using ha
  plaq_lt _ _ _ _ _ := by
    have : 0 < cF * a * (S.spacing 0 / S.spacing n) ^ 2 := by
      have := S.spacing_pos 0
      have := S.spacing_pos n
      positivity
    simpa [PairOn.toConfig_trivial, hs, hs2, ntr] using this
  J_mem _ := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  size := ⟨0, le_rfl, ha, HasDivergenceSize.of_norm_le le_rfl fun _ _ ↦
    ⟨GaugeGroup.lie_subset_lieC G.zero_mem_lie, by simp⟩⟩

/-- **The trivial pair lies in `𝒮_n(1)|_X`**, for a positive radius and `c_F > 0`. -/
theorem trivial_mem_stepNbhd (ha : 0 < a) (hcF : 0 < cF) :
    (PairOn.trivial : PairOn N X) ∈ stepNbhd G S βd cF n a 1 X :=
  ⟨0, isStepNbhdRep_trivial ha hcF⟩

/-! ### The real configurations of the step of a term -/

namespace CoreTerm

variable {C : CubeSystem} {G : GaugeGroup N} {k : ℕ} (t : CoreTerm C G k)

/-- **The real configurations of the step of a term, with their outer variables** ([WL]
`def:dressed-loop`(iii): "the trivial configuration, the backgrounds `U_k(V_k)` of the block
fields `V_k` in the support of the test functions of the term, and the transforms of these by
`G`-valued gauge transformations"): the gauge transforms `v • 1` of the trivial configuration with
the outer variables `0`, and the gauge transforms `v • U` of the backgrounds `U` of the term at the
fields of its support, with the outer variables of the term rotated by the adjoint action of `v`
(as in the covariance law of the insertions, `DressedLoopForm.IsDressed`). -/
def realPoints : Set (GField G C.size × ((j : ℕ) → Form1 N (C.cellNum j))) :=
  {p | ∃ v : GaugeTransform G.carrier C.size, p = (v • 1, 0) ∨ ∃ x, t.integrand x ≠ 0 ∧
    p = (v • t.backgroundField x, C.adLatticeForms (fun y ↦ (v y : GLN)) (t.outerVariables x))}

/-- The trivial configuration with the outer variables `0` is a real configuration of the step. -/
theorem one_mem_realPoints : ((1 : GField G C.size), 0) ∈ t.realPoints :=
  ⟨1, .inl (by rw [one_smul])⟩

/-- The background of the term at a field of its support, with the outer variables, is a real
configuration of the step. -/
theorem mem_realPoints_of_integrand_ne_zero {x : t.Field} (hx : t.integrand x ≠ 0) :
    (t.backgroundField x, t.outerVariables x) ∈ t.realPoints := by
  refine ⟨1, .inr ⟨x, hx, ?_⟩⟩
  have h1 : (fun y ↦ ((1 : GaugeTransform G.carrier C.size) y : GLN)) = 1 := rfl
  rw [one_smul, h1, C.adLatticeForms_one]

/-- **The real configurations are invariant under the gauge transformations with values in `G`**,
the outer variables rotating by the adjoint action. -/
theorem smul_mem_realPoints {p : GField G C.size × ((j : ℕ) → Form1 N (C.cellNum j))}
    (hp : p ∈ t.realPoints) (w : GaugeTransform G.carrier C.size) :
    (w • p.1, C.adLatticeForms (fun y ↦ (w y : GLN)) p.2) ∈ t.realPoints := by
  have hmul (v : GaugeTransform G.carrier C.size) :
      (fun y ↦ ((w * v) y : GLN)) = (fun y ↦ (w y : GLN)) * fun y ↦ (v y : GLN) := rfl
  obtain ⟨v, rfl | ⟨x, hx, rfl⟩⟩ := hp
  · refine ⟨w * v, .inl ?_⟩
    have h0 : C.adLatticeForms (fun y ↦ (w y : GLN)) (0 : (j : ℕ) → Form1 N (C.cellNum j)) =
        0 := by
      funext j
      rcases le_or_gt j C.k with hj | hj
      · rw [Scales.adLatticeForms_of_le _ _ hj]
        funext μ y
        change _ * (0 : Mat) * _ = 0
        simp
      · rw [Scales.adLatticeForms_of_lt _ _ hj]
    rw [mul_smul, h0]
  · exact ⟨w * v, .inr ⟨x, hx, by rw [mul_smul, hmul, C.adLatticeForms_adLatticeForms]⟩⟩

/-- **The pairs of the sets `𝒮_k(U)` about the real configurations of the step** ([WL]
`def:dressed-loop`(iii): "The space of the step `k` contains the sets `𝒮_k(U)`"), with the outer
variables of the real configuration: the pairs `(q, o)` on the torus with `q ∈ 𝒮_k(U)` for a real
configuration `(U, o)` of the step (`realPoints`), with the radius `a` (the radius `𝖺_k` of the
step, `stepRadius`), the constant `c_F` and the Hölder exponent `β_d`. -/
def stepNbhdPoints (βd cF a : ℝ) :
    Set (PairOn N (univ : Finset (Site C.size)) × ((j : ℕ) → Form1 N (C.cellNum j))) :=
  {p | ∃ V, (V, p.2) ∈ t.realPoints ∧ p.1 ∈ stepNbhd G C.toScales βd cF k a V.toConfig univ}

/-- The pairs of `𝒮_k(U)` about a real configuration `(U, o)` of the step, with the outer variables
`o`, are pairs of `stepNbhdPoints`. -/
theorem mk_mem_stepNbhdPoints {βd cF a : ℝ} {V : GField G C.size}
    {o : (j : ℕ) → Form1 N (C.cellNum j)} (hV : (V, o) ∈ t.realPoints)
    {q : PairOn N (univ : Finset (Site C.size))}
    (hq : q ∈ stepNbhd G C.toScales βd cF k a V.toConfig univ) :
    (q, o) ∈ t.stepNbhdPoints βd cF a :=
  ⟨V, hV, hq⟩

/-- **The reference data is a point of `𝒮_k(1)`** ([WL] `def:dressed-loop`(iii)), for a positive
radius and `c_F > 0`. -/
theorem trivial_mem_stepNbhdPoints {βd cF a : ℝ} (ha : 0 < a) (hcF : 0 < cF) :
    (PairOn.trivial, 0) ∈ t.stepNbhdPoints βd cF a :=
  t.mk_mem_stepNbhdPoints t.one_mem_realPoints (by
    rw [GField.toConfig_one]
    exact trivial_mem_stepNbhd ha hcF)

end CoreTerm

end CoreLean.WilsonLoop
