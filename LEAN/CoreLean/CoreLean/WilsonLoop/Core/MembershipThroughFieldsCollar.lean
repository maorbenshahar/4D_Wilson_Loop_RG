module

public import CoreLean.WilsonLoop.Core.MembershipThroughRegular
public import CoreLean.WilsonLoop.Core.ProductForm
public import CoreLean.WilsonLoop.Lattice.SiteBoundary

/-!
# Sites read by the third pair at a common boundary

## Main statements

* `Geometry.mem_Y₁_of_dinf_le_unit_add_two` locates the full ball and two further
  steps for centres in the later `Y₃`, even for consecutive levels.
* `exists_unitNorm_pos_of_boundary` exhibits a form zero throughout a proper domain
  with positive ambient unit norm at one of its sites.

## Implementation notes

In “The first and the third condition” of Core `prop:third-pair-base`, the far case
uses the frame identity at neighbours of every site of the enlarged domain.
`prop:third-pair`(i) gives the identity on bonds of the earlier `Y₁`. At a common
boundary the shifted bond need not belong to it. The example tests locality of
`unitNorm` only, without assuming that the form occurs in an operation.

## References

Core `def:chain-base`(iii), `eq:unit-norms`, `prop:third-pair-base`,
`prop:membership-through`, `eq:through-product`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports

/-- At the trivial background, forms agreeing even at all initial sites in a
proper nonempty domain can have different first bounds of `eq:base` there.
The difference can be detected for every choice of positive unit. -/
theorem exists_unitNorm_pos_of_boundary {S : Scales} {Λ : Finset (Site S.size)}
    (hΛ : Λ.Nonempty) {y : Site S.size} (hy : y ∉ Λ) (N : ℕ) [NeZero N] :
    ∃ x ∈ Λ, ∃ c : Form1 N S.size, (∀ z ∈ Λ, ∀ ν, c ν z = 0) ∧
      ∀ a : ℝ, 0 < a → 0 < unitNorm 1 c a x := by
  classical
  obtain ⟨x, μ, hx, hμ⟩ := Site.exists_boundary_bond hΛ.to_set ⟨y, hy⟩
  rw [mem_coe] at hx hμ
  let c : Form1 N S.size := fun _ z ↦ if z ∈ Λ then 0 else 1
  refine ⟨x, hx, c, fun z hz _ ↦ ite_eq_left hz, fun a ha ↦ ?_⟩
  have h : gradU (S.spacing 0 : ℂ) 1 c (μ, μ) x ≠ 0 := by
    intro he
    have e := spacing_smul_gradU (S := S) (U := 1) (c := c) (x := x) μ μ
    simp [he, c, hx, hμ, Ad_one] at e
  exact (mul_pos (sq_pos_of_pos ha) (norm_pos_iff.mpr h)).trans_le
    (sq_mul_norm_gradU_le_unitNorm ha.le _)

namespace ThroughFormation.Geometry

variable {N R : ℕ} {G : GaugeGroup N} {C : CubeSystem} {𝔟 : BoundaryParams C G}
  {T : ThroughFormation} (D : T.Geometry 𝔟 R) {s r : Fin (R + 1)} {x z : Site C.size}

/-- **Interior reads in Core `prop:membership-through`.** If the centre is in
the later `Y₃`, the old domain contains every endpoint of the translated bonds
needed for `eq:link-product` in any of the three settings. -/
theorem mem_Y₁_of_dinf_le_unit_add_two (hs : s < r) (hx : x ∈ (D.level r).Y₃)
    (hz : C.spacing 0 * dinf x z ≤ D.units r x + 2 * C.spacing 0) :
    z ∈ (D.level s).Y₁ := by
  refine D.Y_subset_Y₁ hs ((D.level r).siteNbhd_subset (mem_siteNbhd.2 ⟨x, hx, ?_⟩))
  have h := 𝔟.twelve_mul_le_pi_side D.large (D.level r).term.ord_le
  rw [CubeSystem.pi_side, mul_assoc] at h
  have hl := pow_pos C.L_pos (T.n r)
  have hm : C.L ^ T.n r ≤ C.L ^ 𝔟.eMc * C.L ^ T.n r :=
    Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  have h₀ := C.spacing_pos 0
  have hu : D.units r x ≤ C.spacing (T.n r) :=
    C.spacing_monotone ((D.level r).m_le D.large x)
  have he := C.toScales.spacing_zero_mul_div_spacing (C.L ^ T.n r) (T.n r)
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  rw [div_self (by positivity), div_eq_one_iff_eq (C.spacing_pos _).ne'] at he
  have hd : (dinf x z : ℝ) ≤ C.L ^ T.n r + 2 := by
    apply le_of_mul_le_mul_left _ h₀
    rw [mul_add, he]
    linarith
  rw [dinf_comm]
  have hd' : dinf x z ≤ C.L ^ T.n r + 2 := by exact_mod_cast hd
  omega

end ThroughFormation.Geometry

end CoreLean.WilsonLoop
