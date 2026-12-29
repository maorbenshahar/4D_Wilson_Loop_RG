module

public import CoreLean.WilsonLoop.Core.MembershipChainRegions
public import CoreLean.WilsonLoop.Core.L1Dist

/-!
# Gauges on the cubes of the third configuration

## Main statement

`ChainEstimates.gauges` proves (E2) of Core `prop:membership-chain` on all
class cubes below the top layer and all sized cubes in the top layer.

## Implementation notes

The trichotomy is explicit. In the mixed case the proof in the Core uses
a witness in the intersection of the cube with both `X` and `K'₂`. Meeting
`X` and meeting the collar separately need not give such a witness for
arbitrary sets. Distances and σ in this file are in units of the fine grid.

## References

Core `def:pair-space-layers`(ii), `prop:third-pair`(iii),
`prop:membership-chain`(a)–(c).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths

variable {C : CubeSystem} {Ω : ℕ → Finset (Site C.size)} {i j m : ℕ}

/-- The two types of cubes in (E2) of Core `def:evaluation-pairs`. -/
def CoverBox.IsLayerCube (Q : CoverBox) (C : CubeSystem) (Ω : ℕ → Finset (Site C.size))
    (j m : ℕ) : Prop :=
  (m < j ∧ Q.IsClassCube (C.L ^ (C.eM + m)) Ω m) ∨
  (m = j ∧ Q.IsSizedCube (C.L ^ (C.eM + m)) ∧ ∀ z ∈ Q.sites, ofs 0 z ∈ Ω m)

/-- The two possible layer indices at a point of the cube in
Core `prop:membership-chain`. -/
theorem CoverBox.IsLayerCube.layer {Q : CoverBox} (h : Q.IsLayerCube C Ω j m)
    {X : Finset (Site C.size)} {z} (hz : z ∈ Q.sites) (hx : ofs 0 z ∈ X) :
    ∃ i ≤ j, ofs 0 z ∈ layerOf Ω j X i ∧ m ≤ i ∧ i ≤ m + 1 := by
  rcases h with ⟨hm, hc⟩ | ⟨rfl, _, hc⟩
  · obtain ⟨h₁, h₂⟩ := mem_sdiff.1 (hc.2.1 z hz)
    by_cases hy : ofs 0 z ∈ Ω (m + 1)
    · refine ⟨m + 1, hm, ?_, by omega, le_rfl⟩
      rcases Nat.eq_or_lt_of_le hm with he | he
      · rw [← he, layerOf_self]
        exact mem_inter.2 ⟨hx, hy⟩
      · rw [layerOf_of_lt Ω X he]
        exact mem_inter.2 ⟨hx, mem_sdiff.2 ⟨hy, h₂⟩⟩
    · refine ⟨m, hm.le, ?_, le_rfl, by omega⟩
      rw [layerOf_of_lt Ω X hm]
      exact mem_inter.2 ⟨hx, mem_sdiff.2 ⟨h₁, hy⟩⟩
  · exact ⟨_, le_rfl, by rw [layerOf_self]; exact mem_inter.2 ⟨hx, hc z hz⟩,
      le_rfl, Nat.le_succ _⟩

/-- The diameter calculation for a mixed cube in Core `prop:membership-chain`.
Here `σ/a₀ = L M R L^h`. -/
theorem CoverBox.IsSizedCube.chain_distance {Q : CoverBox} {h R Mc : ℕ}
    (hq : Q.IsSizedCube (C.L ^ (C.eM + m))) (hm : m ≤ h) (hL : 28 ≤ C.L)
    (hR : C.L ≤ R) (hc : Mc ≤ C.M) {z w} (hz : z ∈ Q.sites) (hw : w ∈ Q.sites) :
    4 * (8 * Mc * C.L ^ h + d1 (ofs (0 : Site C.size) z) (ofs 0 w)) ≤
      C.L * C.M * R * C.L ^ h := by
  have hd : dinf (ofs (0 : Site C.size) z) (ofs 0 w) ≤ Q.side := by
    apply dinf_ofs_le
    intro ν
    have := Q.len_le_side ν
    have h₁ := hz ν
    have h₂ := hw ν
    rw [abs_le]
    omega
  have hq' : Q.side ≤ 20 * C.M * C.L ^ h := by
    refine hq.2.2.2.trans ?_
    rw [pow_add, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hm)
  have hd' := (d1_le_four_dinf _ _).trans (Nat.mul_le_mul_left 4 (hd.trans hq'))
  have hr : 352 ≤ C.L * R := by nlinarith
  have hm' := Nat.mul_le_mul_right (C.L ^ h) hc
  linarith only [hd', hm', Nat.mul_le_mul_right (C.M * C.L ^ h) hr]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {P : PairSpaceParams N C G}
  {X D O B W Z K : Finset (Site C.size)} {ρ : EvaluationRadii} {θb Cα : ℝ}

namespace ChainEstimates

variable (E : ChainEstimates P X D O B W Z K)

/-- Mixed case of (E2). Use the identity transformation and restrict the
ordinary box field to the lifted bonds and difference cells of `Q ∩ X`. -/
theorem mixed_gauge {Q : CoverBox} (hq : Q.IsSizedCube (C.L ^ (C.eM + m)))
    (hK : ∀ z ∈ Q.sites, ofs 0 z ∈ X → ofs 0 z ∈ K)
    (hm : m ≤ E.h) (hr : C.spacing m / C.spacing E.h * (E.C₃₂ * E.eh) ≤ ρ.θ * ρ.ρ₀ m) :
    HasGaugeOn G (C.spacing 0) E.V {z | z ∈ Q.sites ∧ ofs 0 z ∈ X}
      (C.spacing m) (Q.side * C.spacing 0 / C.spacing m * P.Br * (ρ.θ * ρ.ρ₀ m)) := by
  have ha := C.spacing_pos m
  have h₀ := C.spacing_pos 0
  have hh := C.spacing_pos E.h
  have hb := P.Br_nonneg
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast Nat.one_le_pow _ _ C.L_pos
  have hside : 10 * C.M * P.Br ≤ Q.side * C.spacing 0 / C.spacing m * P.Br := by
    have he : 10 * (C.L : ℝ) ^ (C.eM + m) * C.spacing 0 / C.spacing m = 10 * C.M := by
      rw [mul_div_assoc, mul_assoc, C.cast_pow_mul_spacing_div, CubeSystem.M, Nat.cast_pow]
    rw [← he]
    gcongr
    exact_mod_cast hq.2.2.1
  have hb' := (one_le_mul_of_one_le_of_one_le (by linarith) P.one_le_Br).trans hside
  have hn (z) (hz : z ∈ Q.sites ∧ ofs 0 z ∈ X) :=
    (unitNorm_le_div_mul ha.le hh (C.spacing_monotone hm)).trans
      ((mul_le_mul_of_nonneg_left (E.box_bound _ (hK z hz.1 hz.2))
        (div_nonneg ha.le hh.le)).trans (hr.trans
          (le_mul_of_one_le_left (mul_nonneg ρ.θ_pos.le (ρ.ρ₀_pos m).le) hb')))
  refine ⟨1, fun μ z ↦ E.boxField μ (ofs 0 z), ?_, ?_⟩
  · intro μ z hz hz'
    have b := mem_bondsIn_ofs (μ := μ) (hK z hz.1 hz.2) (hK _ hz'.1 hz'.2)
    refine ⟨E.box_real _ b, ?_, (mul_norm_le_unitNorm ha.le μ).trans (hn z hz)⟩
    simpa [expMul] using E.box_eq _ b
  · intro μ ν z hz _ _ _
    have h := (sq_mul_norm_gradU_le_unitNorm ha.le (μ, ν)).trans (hn z hz)
    simpa only [Transports.gradU, Dfw, Pi.one_apply, Ad_one, ofs_add_single_one] using h

/-- **The three cases of (E2)** in Core `prop:membership-chain`. The first
alternative of `hcases` is hypothesis (a) on the exterior cubes. The second
uses the gauges of (c). In the last alternative the witness can lie one
layer above the index of the cube, using the second inequality of (b).
The conditions involving `R` and the box error are local to `B`. -/
theorem gauges {R Mc : ℕ} (hL : 28 ≤ C.L) (hc : Mc ≤ C.M)
    (hβ : P.β ≤ 1 / 4) (hα : 1 ≤ Cα) (hρ : ∀ i ≤ j, ρ.ρ₀ i ≤ Cα * ρ.ρ₁ i)
    (hθ : θb ≤ ρ.θ)
    (hh : HasLayerGauges C G P.Br Ω j W (ρ.scaledBy P.β j θb).box E.last)
    (hcollar : ∀ x ∈ B, ∀ y ∈ X, 4 * (8 * Mc * C.L ^ E.h + d1 x y) ≤
      C.L * C.M * R * C.L ^ E.h → y ∈ K)
    (hbox : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i, x ∈ B →
      C.L ≤ R ∧ i ≤ E.h ∧ 0 ≤ E.eh ∧ ∀ m ≤ i, i ≤ m + 1 →
        C.spacing m / C.spacing E.h * E.eh ≤ ρ.excessRoom P.β E.C₂₉ E.C₃₂ Cα * ρ.ρ₀ m)
    (hcases : ∀ m, ∀ Q : CoverBox, Q.IsLayerCube C Ω j m →
      ((∀ z ∈ Q.sites, ofs 0 z ∈ X → ofs 0 z ∈ O) ∧
        HasGaugeOn G (C.spacing 0) E.U {z | z ∈ Q.sites ∧ ofs 0 z ∈ X}
          (C.spacing m) (Q.side * C.spacing 0 / C.spacing m * P.Br * (ρ.θ * ρ.ρ₀ m))) ∨
      (∀ z ∈ Q.sites, ofs 0 z ∈ X → ofs 0 z ∈ W) ∨
      ∃ z ∈ Q.sites, ofs 0 z ∈ X ∧ ofs 0 z ∈ B) :
    HasLayerGauges C G P.Br Ω j X (ρ.scaledBounds P.β j).box E.V := by
  have gauge (m) (Q : CoverBox) (hQ : Q.IsLayerCube C Ω j m) :
      HasGaugeOn G (C.spacing 0) E.V {z | z ∈ Q.sites ∧ ofs 0 z ∈ X}
        (C.spacing m) (Q.side * C.spacing 0 / C.spacing m * P.Br * (ρ.θ * ρ.ρ₀ m)) := by
    rcases hcases m Q hQ with ⟨ho, hu⟩ | hw | ⟨z, hz, hx, hb⟩
    · exact HasGaugeOn.congr_of_subset E.outer_real.symm (fun y hy ↦ ho y hy.1 hy.2)
        (hu.gauge (u := fun y ↦ E.v y) fun _ _ ↦ (E.v _).2)
    · have hv : HasGaugeOn G (C.spacing 0) E.last {z | z ∈ Q.sites ∧ ofs 0 z ∈ W}
          (C.spacing m) (Q.side * C.spacing 0 / C.spacing m * P.Br * (θb * ρ.ρ₀ m)) := by
        rcases hQ with ⟨hm, hc'⟩ | ⟨rfl, hq, ho⟩
        · exact hh.box_class m hm Q hc'
        · exact hh.box_top Q hq ho
      have hg := HasGaugeOn.congr_of_subset (D := {z | z ∈ Q.sites ∧ ofs 0 z ∈ W})
        E.inside (fun _ hz ↦ hz.2)
        (hv.gauge (u := fun y ↦ E.w y) fun _ _ ↦ (E.w _).2)
      refine (hg.mono (D' := {z | z ∈ Q.sites ∧ ofs 0 z ∈ X})
        (fun y hy ↦ ⟨hy.1, hw y hy.1 hy.2⟩)).mono_const ?_
      have := P.Br_nonneg
      have := C.spacing_pos 0
      have := C.spacing_pos m
      have := ρ.ρ₀_pos m
      gcongr
    · obtain ⟨i, hi, hxi, hmi, hi'⟩ := hQ.layer hz hx
      obtain ⟨hR, hih, he, hr⟩ := hbox i hi _ hxi hb
      have hq : Q.IsSizedCube (C.L ^ (C.eM + m)) :=
        hQ.elim (fun h ↦ h.2.1) (fun h ↦ h.2.1)
      refine E.mixed_gauge hq (fun y hy hy' ↦ hcollar _ hb _ hy'
        (hq.chain_distance (hmi.trans hih) hL hR hc hz hy)) (hmi.trans hih) ?_
      have hn := (unitNorm_nonneg (C.spacing_pos E.h).le).trans (E.box_form _ hb)
      have h := (E.box_room hβ hα (hρ m (hmi.trans hi)) he hn (hr m hmi hi') j).1
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ρ.θ_pos.le
        (layerFactor_le_one P.β_pos.le j m)) (ρ.ρ₀_pos m).le)
  exact ⟨fun m hm Q hq ↦ gauge m Q (.inl ⟨hm, hq⟩),
    fun Q hq ho ↦ gauge j Q (.inr ⟨rfl, hq, ho⟩)⟩

end ChainEstimates

end CoreLean.WilsonLoop
