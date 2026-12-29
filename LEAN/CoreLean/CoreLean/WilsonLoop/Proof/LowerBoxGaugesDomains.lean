module

public import CoreLean.WilsonLoop.Core.RegularRepresentative
public import CoreLean.WilsonLoop.Proof.LowerBoxGauges
public import CoreLean.WilsonLoop.Proof.LowerScaleActualDomains

/-!
# The domains of the lower readings over regular fields

Core `lem:sets-in-spaces`, `prop:lower-scale-chain`: when the real part of a pair is regular on a
margin about the set `X` on which the pair is read, the two additional inputs
`HasLowerRegularGauges` of the inclusion in the space of `def:pair-space` hold: the gauges of the
boxes of condition (i), and the derived charts of condition (iv).

## Main statements

* `exists_hasLowerRegularGauges`: the two inputs, for a pair `e^{ia₀A'}U` over a regular field.
* `exists_hasLowerRegularGauges_of_mem_regularFields`: the same over the fields of `𝔘_W(α)`, for a
  given radius of the space and a small `α`.
* `IsConstructionPair.mem_pairSpace_of_forall_hasLowerRegularGauges`: a pair of the constructions
  lies in the space of the scale if the inputs hold over its real part.

## Implementation notes

The constants are chosen in the order of the Core: the radius `α₀` of the space is at most a number
`a`; the regularity `t` of the real part is small against `α₀` and against `M⁻¹`, and so is the
form `A'` against `α₀`.  All the numbers depend on `G`, `L` and the numbers `P₀` of the derived
configurations only.

## References

Core `lem:sets-in-spaces`, `lem:regular-representative`, `def:pair-space`, `prop:lower-scale-chain`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices LatticePaths Finset RetainedSmallField

open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Regular

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The inputs of `lem:sets-in-spaces` over a regular field** (Core `lem:sets-in-spaces`, (a) of
its proof, and `lem:regular-representative`, condition (iv)): there are `m₀`, `a, c > 0` and
`B ≥ 0` with the following property, for `e_M ≥ m₀`.  Let `U` be regular in the unit `a_j` with the
constant `t` at the sites within the distance `M a_{j-1}` of `X`, and let the configuration of `q`
be `e^{ia₀A'}U` on `X` with `a_j‖A'‖ ≤ s`.  If `α₀ ≤ a`, `M t ≤ c`, `B t ≤ α₀` and `s ≤ c α₀`, then
the boxes in `X` have the gauges of `def:pair-space`(i), and the derived configurations satisfy
`def:pair-space`(iv), with the radius `α₀`. -/
theorem exists_hasLowerRegularGauges (hG : G.LieInput) {L : ℕ} (hL : 9 ≤ L)
    {P₀ : DerivedConstants hG L} (hP₀ : P₀.Good) :
    ∃ (m₀ : ℕ) (a c B : ℝ), 0 < a ∧ 0 < c ∧ 0 ≤ B ∧ ∀ {C : CubeSystem}, C.L = L → m₀ ≤ C.eM →
      ∀ P : PairSpaceParams N C G, P.setting.consts.SameNumbers P₀ → ∀ {j : ℕ}, j ≤ C.k →
      ∀ {X : Finset (Site C.size)} {q : PairOn N X} {U : GField G C.size} {A' : Form1 N C.size}
        {α₀ t s : ℝ}, α₀ ≤ a → 0 ≤ t → C.M * t ≤ c → B * t ≤ α₀ → 0 ≤ s → s ≤ c * α₀ →
      U.IsRegularOn C.toScales hG j (siteNbhd X (C.M * C.L ^ (j - 1))) t →
      (∀ b : bondsIn X, q.U b =
        expU ((Complex.I * C.spacing 0) • A' b.1.1 b.1.2) * (U b.1.1 b.1.2).val) →
      (∀ b ∈ bondsIn X, A' b.1 b.2 ∈ G.lieC) →
      (∀ b ∈ bondsIn X, C.spacing j * ‖A' b.1 b.2‖ ≤ s) →
        HasLowerRegularGauges P j q (SupportField.restrict X U) α₀ := by
  by_cases hodd : Odd L
  swap
  · exact ⟨0, 1, 1, 0, one_pos, one_pos, le_rfl, fun hCL ↦ absurd (hCL ▸ Scales.odd_L _) hodd⟩
  obtain ⟨m₀, c₁, B₁, hc₁, hB₁, hbox⟩ := exists_hasGaugeOn_box (G := G) hG (by omega : 5 ≤ L)
  obtain ⟨a, c₂, ha, hc₂, hder⟩ := exists_derived_of_regular G hG
    (SeqDom.torus L hodd (by omega)) P₀ hP₀
  have hB₃ : 1 ≤ P₀.B₃ := hP₀.2.2.2.2.2.1
  refine ⟨m₀, a, min c₁ c₂, max B₁ (4 * L ^ 2 * P₀.B₃), ha, lt_min hc₁ hc₂,
    hB₁.trans (le_max_left _ _), ?_⟩
  intro C hCL hCe P hP j hj X q U A' α₀ t s hα₀ ht hMt hBt hs hsα hU hq hA hAs
  have hsub : X ⊆ siteNbhd X (C.M * C.L ^ (j - 1)) := subset_siteNbhd _ _
  have hVU : EqOnBondsIn X U.toConfig ((SupportField.restrict X U).extend 1).toConfig := by
    simpa only [SupportField.extend_restrict] using
      SupportField.eqOnBondsIn_extend U 1 (SupportField.restrict X U)
  have hα : 0 ≤ α₀ := (mul_nonneg (hB₁.trans (le_max_left _ _)) ht).trans hBt
  refine ⟨fun H hH hside hHX ↦ ((hbox hCL hCe hj ht (hMt.trans (min_le_left _ _)) hU H hH hside
    hHX).congr_of_subset hVU hHX).mono_const ?_, ?_⟩
  · have h₁ : B₁ * t ≤ P.Br * α₀ :=
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) ht).trans hBt).trans
        (le_mul_of_one_le_left hα P.one_le_Br)
    rw [mul_assoc _ P.Br]
    have := C.spacing_pos 0
    have := C.spacing_pos j
    gcongr
  · refine hder P hCL hP (by omega) hα₀ ht hs ?_
      (hsα.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hα)) hq ?_ hA hAs
    · rw [hCL]
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _) ht).trans hBt
    · intro x μ ν hne hx
      have hp := plaqDev_le_of_forall_mem_plaquettesIn (V := U) (mul_nonneg ht (sq_nonneg _))
        hU.plaqDev_le (hx.trans hsub)
      refine le_trans (le_of_eq ?_) hp
      rw [plaqDev_congr (p := (x, μ, ν)) (hVU.symm.mono hx)]

/-- **The inputs of `lem:sets-in-spaces` over a field of `𝔘_W(α)`** (Core `lem:sets-in-spaces`,
with `lem:gauge-margin` for the sequence of the field): for `e_M ≥ m₀` and every radius
`0 < α₀ ≤ a` there is an `α > 0` such that for every sequence with a block size of at least `M` the
inputs hold with `α₀` on every set `X ⊆ Ω_j` whose margin of the width `M a_{j-1}` lies in `W`,
at every pair of the form `e^{ia₀A'}U`, `U ∈ 𝔘_W(α)`, with
`a_j‖A'‖ ≤ c α₀`.  With `A' = 0` this is the case of the pair `(U, J(U))`. -/
theorem exists_hasLowerRegularGauges_of_mem_regularFields (hG : G.LieInput) {L : ℕ} (hL : 9 ≤ L)
    {P₀ : DerivedConstants hG L} (hP₀ : P₀.Good) :
    ∃ (m₀ : ℕ) (a c : ℝ), 0 < a ∧ 0 < c ∧ ∀ {eM : ℕ}, m₀ ≤ eM → ∀ {α₀ : ℝ}, 0 < α₀ → α₀ ≤ a →
      ∃ α : ℝ, 0 < α ∧ ∀ {C : CubeSystem}, C.L = L → C.eM = eM →
      ∀ P : PairSpaceParams N C G, P.setting.consts.SameNumbers P₀ →
      ∀ {e R : ℕ} {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R}, C.eM ≤ e → 1 ≤ R →
      ∀ {j : ℕ}, j ≤ C.k → ∀ {X W : Finset (Site C.size)}, X ⊆ D.Ω j →
      siteNbhd X (C.M * C.L ^ (j - 1)) ⊆ W →
      ∀ {U : SupportField G W}, U ∈ regularFields D W hG α →
      ∀ {q : PairOn N X} {A' : Form1 N C.size},
      (∀ b : bondsIn X, q.U b =
        expU ((Complex.I * C.spacing 0) • A' b.1.1 b.1.2) * (U.extend 1 b.1.1 b.1.2).val) →
      (∀ b ∈ bondsIn X, A' b.1 b.2 ∈ G.lieC) →
      (∀ b ∈ bondsIn X, C.spacing j * ‖A' b.1 b.2‖ ≤ c * α₀) →
        HasLowerRegularGauges P j q (SupportField.restrict X (U.extend 1)) α₀ := by
  obtain ⟨m₀, a, c, B, ha, hc, hB, H⟩ := exists_hasLowerRegularGauges (G := G) hG hL hP₀
  refine ⟨m₀, a, c, ha, hc, fun {eM} heM {α₀} hα₀ hα₀a ↦ ?_⟩
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨min (c / (L ^ eM * L ^ 3)) (α₀ / ((B + 1) * L ^ 3)), by positivity, ?_⟩
  set α : ℝ := min (c / (L ^ eM * L ^ 3)) (α₀ / ((B + 1) * L ^ 3)) with hα
  have hα_pos : 0 < α := by positivity
  intro C hCL hCe P hP e R he D heM' hR j hj X W hX hXW U hU q A' hq hA hAs
  have hCM : (C.M : ℝ) = L ^ eM := by rw [← hCL, ← hCe]; exact Nat.cast_pow _ _
  have h₁ := (le_div_iff₀ (by positivity)).1 (min_le_left (c / (L ^ eM * L ^ 3))
    (α₀ / ((B + 1) * L ^ 3)))
  have h₂ := (le_div_iff₀ (by positivity)).1 (min_le_right (c / (L ^ eM * L ^ 3))
    (α₀ / ((B + 1) * L ^ 3)))
  rw [← hα] at h₁ h₂
  have h₃ : 0 ≤ (L : ℝ) ^ 3 * α := by positivity
  refine H hCL (hCe ▸ heM) P hP hj (t := C.L ^ 3 * α) hα₀a (by rwa [hCL]) ?_ ?_
    (mul_nonneg hc.le hα₀.le) le_rfl
    (GField.isRegularOn_of_mem_regularFields hR hj hX
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right C.L_pos heM')) hXW hα_pos.le hU 1) hq hA hAs
  · rw [hCM, hCL]
    linarith
  · rw [hCL]
    linarith

end Regular

/-- **A pair of the constructions in the space of the scale** (Core `lem:sets-in-spaces`, used in
`prop:lower-scale-chain` for the regular terms of a cell): the conditions (i)–(iii) of
`def:pair-space` hold for the real part of the formation, whose form is at most `ρ_{1,j}` in the
unit `a_j` on a subset of `Ω_j`; so it is enough to know the inputs `HasLowerRegularGauges` at the
pairs over this real part with forms of this size. -/
theorem IsConstructionPair.mem_pairSpace_of_forall_hasLowerRegularGauges {C : CubeSystem}
    {P : PairSpaceParams N C G} {𝓚 : ConstructionClasses C G} {R : EvaluationRadii}
    {D : ℕ → Set (Finset (Site C.size))} {n : ℕ} {ℓ : Label C n} {j : ℕ}
    {X Y : Finset (Site C.size)} {U : SupportField G Y} {o : ℕ∞} {κ : ConstructionKind}
    {F : Form1 N C.size} {Pe : Type*} {A : TermArgument N C.size Pe} {α₀ α₁ : ℝ}
    (h : IsConstructionPair P D R 𝓚 o κ ℓ.Ω j Y (A.pairOn Y) U F) (hXY : X ⊆ Y) (hX : X ⊆ ℓ.Ω j)
    (h₀ : R.ρ₀ j ≤ α₀) (h₁ : R.ρ₁ j ≤ α₁)
    (hg : ∀ (q : PairOn N X) (A' : Form1 N C.size),
      (∀ b : bondsIn X, q.U b =
        expU ((Complex.I * C.spacing 0) • A' b.1.1 b.1.2) * (U.extend 1 b.1.1 b.1.2).val) →
      (∀ b ∈ bondsIn X, A' b.1 b.2 ∈ G.lieC) →
      (∀ b ∈ bondsIn X, C.spacing j * ‖A' b.1 b.2‖ ≤ R.ρ₁ j) →
        HasLowerRegularGauges P j q (SupportField.restrict X (U.extend 1)) α₀) :
    A.pairOn X ∈ pairSpace P j X α₀ α₁ α₀ := by
  -- the gauges of the boxes do not depend on the form: they are those of the pair with `A' = 0`
  have hbox := (hg (PairOn.ofConfig X (U.extend 1).toConfig 0) 0 (fun b ↦ by ext1; simp)
    (fun _ _ ↦ (GaugeGroup.mem_lieCSubmodule P.setting.hG).1 (zero_mem _))
    fun _ _ ↦ by simpa using (R.ρ₁_pos j).le).box
  obtain ⟨A', hA'⟩ := h.exists_isPairSpaceRep_on_subset hXY hX h₀ le_rfl hbox
  exact h.mem_pairSpace_on_subset hXY hX h₀ h₁ (hg _ A' hA'.eq hA'.form_mem hA'.form_le)

end CoreLean.WilsonLoop

end
