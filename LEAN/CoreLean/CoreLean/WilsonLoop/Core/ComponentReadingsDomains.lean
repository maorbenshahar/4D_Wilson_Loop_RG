module

public import CoreLean.WilsonLoop.Core.ComponentReadings
public import CoreLean.WilsonLoop.Core.ComponentReadingsCube
public import CoreLean.WilsonLoop.Core.LastTestBackground

/-!
# Domains of the readings of a component

In Core `lem:component-cost`, outside the separate lower-scale estimate,
the two regular families and the remainders are read at the last scale.
Boundary terms are read at every scale. The subtraction at the identity is
licensed by `def:density`(v). The test on the coupling uses only the four
corners of plaquettes based in the support of the hat.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open CubeGrid Label

variable {N n : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {u : CoreTerm C G n} {d : DensityConstants C G} {S : DensitySpaces N C}
  {D : DensityCouplings N C} {A : TermArgument N C.size u.Pending}
  {B : Finset (C.pi n u.label.ord_le).Idx} {k : TermIndex C}

namespace CoreTerm

/-- Family domains used in the body in `lem:component-cost`, at one argument.
Only the pair on the sites of the relevant family is tested. The cell terms
belong to the lower-scale estimate and the relics are excluded separately. -/
structure BodyDomains (u : CoreTerm C G n) (d : DensityConstants C G) (S : DensitySpaces N C)
    (B : Finset (C.pi n u.label.ord_le).Idx) (A : TermArgument N C.size u.Pending) : Prop where
  regular : ∀ j : Fin n, j.val + 1 = n →
    ∀ X ∈ Cubes.domains (C.pi (j + 1) (u.label.succ_le_k j)).num,
    u.label.topDomain (u.label.succ_le_k j) X ⊆ B →
    (C.pi (j + 1) (u.label.succ_le_k j)).unionSites X ⊆ u.label.Λ (j + 1) →
    A.pairOn _ ∈ S.regularPairs d (j + 1) (u.label.succ_le_k j) X ∧
      A.pairOn _ ∈ S.derived (j + 1) (u.label.succ_le_k j) X
  remainder : ∀ j : Fin n, j.val + 1 = n → ∀ X ∈ u.action.rDomains u.label j,
    u.label.topDomain (u.label.succ_le_k j) X ⊆ B → A.pairOn _ ∈ (u.rFamily j).domain X
  boundary : ∀ j : Fin n, ∀ X ∈ u.label.boundaryDomains j,
    u.label.topDomain (u.label.succ_le_k j) X ⊆ B →
    (A.pairOn _, A.rotation, fun i : Fin (j + 1) ↦ A.boundary (i + 1)) ∈
      (u.bFamily j).domain X A.fields A.pending

/-- The subtraction at the identity in `def:lower-cells` for the two families. -/
def HasRegularOne (u : CoreTerm C G n) (d : DensityConstants C G) (S : DensitySpaces N C) : Prop :=
  ∀ j : Fin n, j.val + 1 = n → ∀ X ∈ Cubes.domains (C.pi (j + 1) (u.label.succ_le_k j)).num,
    (C.pi (j + 1) (u.label.succ_le_k j)).unionSites X ⊆ u.label.Λ (j + 1) →
    PairOn.trivial ∈ S.regularPairs d (j + 1) (u.label.succ_le_k j) X ∧
      PairOn.trivial ∈ S.derived (j + 1) (u.label.succ_le_k j) X

/-- Both domain conditions at a field of the density, Core `def:density`(v).
The identity assertion is independent of the argument of the chain. -/
theorem IsDensityTerm.bodyDomains (hu : u.IsDensityTerm d D S) {x : u.Field}
    (hx : x ∈ u.history) (ht : u.testFunction d x ≠ 0) :
    u.HasRegularOne d S ∧ ∀ B, u.BodyDomains d S B
      (.ofCurrent (C.spacing 0 : ℂ) d.hG (u.backgroundConfig x) (u.fluct x) (u.pending x)
        (u.boundaryField x)) := by
  have h := hu.backgroundIn x hx ht
  refine ⟨fun j _ X hX hs ↦ ?_, fun _ ↦
    ⟨fun j _ X hX _ hs ↦ h.regular j X hX hs _ (Set.mem_insert _ _),
      fun j _ X hX _ ↦ h.rTerm j X hX _ (Set.mem_insert _ _),
      fun j X hX _ ↦ h.boundary j X hX⟩⟩
  simpa only [PairOn.ofCurrent_one] using h.regular j X hX hs 1 (by simp)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The plaquette test on the support of one hat of `lem:component-cost`. -/
def CouplingTest (u : CoreTerm C G n) (A : TermArgument N C.size u.Pending)
    (z : (C.cells n u.label.ord_le).Idx) : Prop :=
  ∀ x, (C.cells n u.label.ord_le).hat z x ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
    ‖((plaq A.config μ ν x : Matˣ) : Mat) - 1‖ ≤ (1 / 2 : ℝ) / ((C.L : ℝ) ^ n) ^ 2

omit [CompactSpace G.carrier] in
/-- Restrict a pair on a body to the domain of a coupling term
(Core `def:term-pieces`, `def:pair-space`). -/
theorem couplingTest_of_body {P : PairSpaceParams N C G} {α₀ α₁ γ₀ : ℝ}
    {z : (C.cells n u.label.ord_le).Idx} {Y : Finset (Site C.size)}
    (hq : A.pairOn Y ∈ pairSpace P n Y α₀ α₁ γ₀) (hα : √N * α₀ ≤ 1 / 2)
    (hz : (C.pi n u.label.ord_le).unionSites (C.couplingDomain u.label.ord_le z) ⊆ Y) :
    u.CouplingTest A z := by
  intro x hx μ ν hμν
  have hπ := Nat.le_of_dvd (C.pi n u.label.ord_le).side_pos
    (CubeSystem.cells_side_dvd_pi u.label.ord_le)
  exact TermArgument.norm_plaq_le_of_mem_pairSpace hq hα hμν
    ((plaqCorners_subset_of_hat_ne_zero hπ hx hμν).trans hz)

omit [CompactSpace G.carrier] [NeZero N] in
/-- A hat with nonzero weight meets the top layer. By separation its whole
support lies in the last two layers (Core `lem:treated-coupling`). -/
private theorem mem_penultimate_of_hat (hsep : u.label.Separated)
    (hφ : u.label.AreCutoffs u.action.cutoff) {z : (C.cells n u.label.ord_le).Idx}
    (hne : u.action.cutoff n * (C.cells n u.label.ord_le).hat z ≠ 0)
    {x : Site C.size} (hx : (C.cells n u.label.ord_le).hat z x ≠ 0) :
    x ∈ u.label.Ω (n - 1) := by
  obtain _ | j := n
  · simp [u.label.Ω_zero]
  by_cases hj : j = 0
  · simp [hj, u.label.Ω_zero]
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hne
  rw [Pi.mul_apply, Pi.zero_apply] at hy
  have hyΩ := u.label.Λ_subset_Ω (j + 1) (show y ∈ u.label.Λ (j + 1) from by
    by_contra h
    exact hy (mul_eq_zero_of_left ((hφ _ u.label.ord_le (Nat.succ_pos _) le_rfl).eq_zero y h) _))
  by_contra h
  have hd := hsep j (Nat.one_le_iff_ne_zero.2 hj) j.lt_succ_self y hyΩ x
    (u.label.compl_Ω_subset_Z j (mem_compl.2 h))
  have h₁ := dinf_lt_of_hat_ne_zero (right_ne_zero_of_mul hy)
  have h₂ := dinf_lt_of_hat_ne_zero hx
  rw [Blocks.dinf_comm] at h₂
  have h₃ := Blocks.dinf_triangle y ((C.cells (j + 1) u.label.ord_le).centre z) x
  rw [C.cells_side] at h₁ h₂
  rw [Nat.mul_assoc 8, Nat.mul_assoc 8] at hd
  have := C.pow_le_M_mul_R_mul_pow (j + 1)
  omega

/-- At the actual chain the test on the whole hat follows from the layer
plaquettes of `prop:chain-membership`(iii). The preceding layer costs a
factor `L²`. Only hats with nonzero cut-off weight are tested. -/
theorem IsDensityTerm.couplingTest_of_layers (hu : u.IsDensityTerm d D S)
    (hsep : u.label.Separated) {w : LayerBounds} {Y : Finset (Site C.size)}
    (hl : HasLayerPlaquettes C u.label.Ω n Y w A.config)
    (hw : ∀ i, n - 1 ≤ i → i ≤ n → √N * w.plaq i * ((C.L : ℝ) ^ 2) ^ (n - i) ≤ 1 / 2)
    {z : (C.cells n u.label.ord_le).Idx}
    (hz : (C.pi n u.label.ord_le).unionSites (C.couplingDomain u.label.ord_le z) ⊆ Y)
    (hne : u.action.cutoff n * (C.cells n u.label.ord_le).hat z ≠ 0) :
    u.CouplingTest A z := by
  intro x hx μ ν hμν
  have hπ := Nat.le_of_dvd (C.pi n u.label.ord_le).side_pos
    (CubeSystem.cells_side_dvd_pi u.label.ord_le)
  have hsub := (plaqCorners_subset_of_hat_ne_zero hπ hx hμν).trans hz
  obtain ⟨i, hi, hin, hm⟩ := exists_mem_layerOf (Nat.sub_le n 1)
    (hsub (mem_plaqCorners_self x μ ν)) (mem_penultimate_of_hat hsep hu.cutoff hne hx)
  refine (opNorm_le_sqrt_mul_hs _).trans
    ((mul_le_mul_of_nonneg_left (hl i hin x μ ν hμν.ne hsub hm) (Real.sqrt_nonneg _)).trans ?_)
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  rw [C.spacing_zero_div_sq_eq_inv, ← mul_assoc]
  have he : ((C.L : ℝ) ^ n) ^ 2 = ((C.L : ℝ) ^ 2) ^ i * ((C.L : ℝ) ^ 2) ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_of_le hin, ← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [he, le_div_iff₀ (by positivity), ← mul_assoc, inv_mul_cancel_right₀ (by positivity)]
  exact hw i hi hin

/-- `def:left-behind` on the part outside `RealLowerScaleBound`. Neither cells
nor relics require a family domain here. -/
theorem BodyDomains.isComponentArgument (h : u.BodyDomains d S B A)
    (hone : u.HasRegularOne d S) (hk : k ∈ u.action.terms u.label)
    (hs : u.action.termDomain u.label k ⊆ B) (hp : 0 < k.scale)
    (hl : ¬ (k.scale < n ∧ boundaryIndexWeight k = 0))
    (hc : ∀ z, k = .coupling n u.label.ord_le z → u.CouplingTest A z) :
    u.IsComponentArgument d S k A := by
  classical
  obtain hk | hk := mem_union.1 hk
  swap
  · obtain ⟨_, _, rfl⟩ := mem_image.1 hk
    exact (Nat.lt_irrefl 0 hp).elim
  obtain ⟨⟨j, hj⟩, -, hm⟩ := mem_biUnion.1 hk
  have htop : boundaryIndexWeight k = 0 → j + 1 = n := by
    intro hw
    exact le_antisymm hj (le_of_not_gt fun l ↦ hl
      ⟨(u.action.scale_of_mem_scaleTerms u.label hm).trans_lt l, hw⟩)
  unfold TermAction.scaleTerms at hm
  simp only [mem_union, mem_image, mem_sigma] at hm
  rcases hm with ((((hm | ⟨⟨z, X⟩, hm, rfl⟩) | ⟨⟨z, X⟩, ⟨-, hX⟩, rfl⟩) |
    ⟨z, -, rfl⟩) | ⟨X, hX, rfl⟩) | ⟨X, hX, rfl⟩
  · split at hm
    · obtain ⟨_, _, rfl⟩ := mem_image.1 hm
      exact (ne_of_lt (show j + 1 < n from by assumption) (htop rfl)).elim
    · simp at hm
  · have he := htop rfl
    subst n
    simp only [TermAction.regularIndices, mem_sigma, lt_self_iff_false, ↓reduceIte] at hm
    obtain ⟨hx, -, hΛ⟩ := mem_filter.1 hm.2
    refine ⟨(h.regular ⟨j, hj⟩ rfl X hx hs hΛ).1, ?_, by simp, by simp⟩
    rintro _ _ he
    cases he
    exact (hone ⟨j, hj⟩ rfl X hx hΛ).1
  · have he := htop rfl
    subst n
    obtain ⟨hx, -, hΛ⟩ := mem_filter.1 hX
    refine ⟨(h.regular ⟨j, hj⟩ rfl X hx hs hΛ).2, by simp, ?_, by simp⟩
    rintro _ _ he
    cases he
    exact (hone ⟨j, hj⟩ rfl X hx hΛ).2
  · have he := htop rfl
    subst n
    refine ⟨trivial, by simp, by simp, ?_⟩
    intro w he
    simpa only [CouplingTest, C.cells_side, Nat.cast_pow] using hc w he
  · exact ⟨h.remainder ⟨j, hj⟩ (htop rfl) X hX hs, by simp, by simp, by simp⟩
  · exact ⟨h.boundary ⟨j, hj⟩ X hX hs, by simp, by simp, by simp⟩

omit [CompactSpace G.carrier] [NeZero N] in
/-- The cell branch of `pairArgument` occurs only in the lower-scale sum
of `lem:component-cost`. -/
theorem ne_cell_of_not_lower (hk : k ∈ u.action.terms u.label)
    (hl : ¬ (k.scale < n ∧ boundaryIndexWeight k = 0))
    (j : ℕ) (hj : j ≤ C.k) (z : (C.pi j hj).Idx) : k ≠ .cell j hj z := by
  classical
  rintro rfl
  rcases mem_union.1 hk with h | h
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 h
    have he : j = i.val + 1 := u.action.scale_of_mem_scaleTerms u.label hi
    have hge : n ≤ i.val + 1 := le_of_not_gt (fun h ↦ hl ⟨he.trans_lt h, rfl⟩)
    simp [TermAction.scaleTerms, not_lt.mpr hge] at hi
  · obtain ⟨_, -, h⟩ := mem_image.1 h
    contradiction

end CoreTerm
end CoreLean.WilsonLoop
