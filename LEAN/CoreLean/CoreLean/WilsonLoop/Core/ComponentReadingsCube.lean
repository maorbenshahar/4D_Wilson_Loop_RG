module

public import CoreLean.WilsonLoop.Core.ActionFamily
public import CoreLean.WilsonLoop.Core.ChainPieceLocality
public import CoreLean.WilsonLoop.Core.ComponentReadingsGeometry
public import CoreLean.WilsonLoop.Core.WilsonTail

/-!
# The outer action on the chain of a piece

Core `prop:lumped-real`, (K4) of `def:left-behind`. On the discs of
`lem:term-pieces`(iii), the pair test at scale `n` bounds each plaquette.
The four powers of the side of a cell cancel against the square of its
plaquette bound. Only the last decrement of the coupling enters.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open CubeGrid Cubes ParamExp

variable {N n : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The plaquette test of `def:pair-space` on the actual configuration, on any
plaquette whose four corners lie in the domain of this reading. -/
theorem TermArgument.norm_plaq_le_of_mem_pairSpace {A : Type*}
    {q : TermArgument N C.size A} {D : Finset (Site C.size)} {P : PairSpaceParams N C G}
    {α₀ α₁ γ₀ : ℝ} (hq : q.pairOn D ∈ pairSpace P n D α₀ α₁ γ₀)
    (hα : √N * α₀ ≤ 1 / 2) {x : Site C.size} {μ ν : Fin 4} (hμν : μ < ν)
    (hx : plaqCorners x μ ν ⊆ D) :
    ‖((plaq q.config μ ν x : Matˣ) : Mat) - 1‖ ≤ (1 / 2 : ℝ) / ((C.L : ℝ) ^ n) ^ 2 := by
  have h := norm_plaq_sub_one_le_of_mem_pairSpace hq hμν.ne hx
  unfold pairOn at h
  rw [plaq_congr_of_bondsIn (PairOn.toConfig_ofConfig _ _) hx] at h
  exact h.trans (div_le_div_of_nonneg_right hα (sq_nonneg _))

/-- The unexpanded action on a cube, with its actual site weights
(Core `lem:term-pieces`(iii), `prop:lumped-real`). -/
theorem TermArgument.norm_weightedAction_cube_le {A : Type*} {hn : n ≤ C.k}
    {q : TermArgument N C.size A} {Δ : (C.pi n hn).Idx} {P : PairSpaceParams N C G}
    {α₀ α₁ γ₀ B : ℝ} {w : Site C.size → ℝ}
    (hw : ∀ x ∈ (C.pi n hn).sites Δ, |w x| ≤ B)
    (hq : q.pairOn ((C.pi n hn).unionSites (enlarge {Δ})) ∈
      pairSpace P n _ α₀ α₁ γ₀) (hα : √N * α₀ ≤ 1 / 2) :
    ‖weightedAction (((C.pi n hn).sites Δ : Set (Site C.size)).indicator w) q.config‖ ≤
      6 * B * (C.M : ℝ) ^ 4 * (1 / 2) ^ 2 := by
  let π := C.pi n hn
  let f := (π.sites Δ : Set (Site C.size)).indicator w
  let t : ℝ := (1 / 2 : ℝ) / ((C.L : ℝ) ^ n) ^ 2
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have ht : t ≤ 1 / 2 := div_le_self (by norm_num) (one_le_pow₀ (one_le_pow₀ hL))
  have hsite (x : Site C.size) :
      ‖∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then (f x : ℂ) * actionTerm q.config μ ν x
        else 0‖ ≤ if x ∈ π.sites Δ then 6 * (B * t ^ 2) else 0 := by
    split_ifs with hx
    · have hterm (μ ν : Fin 4) :
          ‖if μ < ν then (f x : ℂ) * actionTerm q.config μ ν x else 0‖ ≤
            if μ < ν then B * t ^ 2 else 0 := by
        split_ifs with hμν
        · have hc : plaqCorners x μ ν ⊆ π.unionSites (enlarge {Δ}) := by
            intro y hy
            exact π.siteNbhd_unionSites_subset_enlarge π.side_pos (mem_siteNbhd.2
              ⟨x, by simpa using hx,
                dinf_le_one_of_mem_plaqCorners hμν.ne hy (mem_plaqCorners_self x μ ν)⟩)
          have hp := norm_plaq_le_of_mem_pairSpace hq hα hμν hc
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show f x = w x from
            Set.indicator_of_mem hx _]
          exact mul_le_mul (hw x hx) ((one_sub_ntr_reW_le_sq (hp.trans ht)).trans
            (pow_le_pow_left₀ (norm_nonneg _) hp 2)) (norm_nonneg _)
            ((abs_nonneg _).trans (hw x hx))
        · simp
      refine (norm_sum_le_of_le _ fun μ _ ↦ norm_sum_le_of_le _ fun ν _ ↦ hterm μ ν).trans_eq ?_
      simp only [Fin.sum_univ_four, Fin.isValue, lt_self_iff_false, ↓reduceIte, Fin.reduceLT]
      ring
    · simp [f, hx]
  refine (norm_sum_le_of_le _ fun x _ ↦ hsite x).trans_eq ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, card_sites]
  have hL' : (C.L : ℝ) ≠ 0 := by positivity
  simp only [π, CubeSystem.pi_side, Nat.cast_pow, Nat.cast_mul, t]
  field_simp

namespace Label

/-- At the sites of an outer cube in the body, use the last layer of the
label in `lem:treated-coupling`(iii). -/
theorem AreSmallOld.abs_invCouplingSq_outer {ℓ : Label C n} {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {Δ : (C.pi n ℓ.ord_le).Idx} {φ : ℕ → Site C.size → ℝ}
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (hY : Y ∈ 𝒳) (hs : ℓ.Separated) (hφ : ℓ.AreCutoffs φ)
    (hΔ : Δ ∈ ℓ.outerPieces 𝒳 ∩ ℓ.bodyCubes Y 0) (g : ℕ → ℝ)
    (x : Site C.size) (hx : x ∈ (C.pi n ℓ.ord_le).sites Δ) :
    |invCouplingSq g φ n x| ≤ (g n ^ 2)⁻¹ + |(g (n - 1) ^ 2)⁻¹ - (g n ^ 2)⁻¹| := by
  obtain ⟨ho, hb⟩ := mem_inter.1 hΔ
  have hΩ := (h𝒳 Y hY).mem_Ω_of_mem_bodyDomain_of_notMem (Nat.zero_le _)
    (x := x) (unionSites_bodyCubes.subset (mem_unionSites.2 (by rwa [mem_sites.1 hx])))
    (fun h ↦ disjoint_left.1 ((mem_filter.1 ho).2 Y hY) hx (ℓ.unionSites_subset_componentNbhd Y h))
  have h := abs_invCouplingSq_sub_le_of_mem_Ω (g := g) hs hφ hΩ
  have ht := abs_sub_abs_le_abs_sub (invCouplingSq g φ n x) ((g n ^ 2)⁻¹)
  rw [abs_of_nonneg (inv_nonneg.2 (sq_nonneg (g n)))] at ht
  linarith

/-- The `CubeExpansion` of (K4) at the actual evaluation, from chain membership
and holomorphy on the discs of `prop:chain-membership`(iii). Both the pair test
and the expansion are used only for the triples which enter this body. -/
theorem ComponentEvaluation.cubeExpansion [CompactSpace G.carrier]
    {V : ParameterSystem} {b : CoreTerm V.toCubeSystem G n}
    {P : ROperationParams} {ρ : b.label.RChoice}
    {hρ : b.label.AreSmallOld P.toOperationParams ρ.treated} {hL : 28 ≤ V.L}
    {𝔫 : StageNumbers V.toCubeSystem G} {Y : Finset (V.pi n b.label.ord_le).Idx}
    (e : ComponentEvaluation b hρ hL 𝔫)
    {hLR : 27 < V.L * V.R n} {s : ℝ} {φ : ℕ → Site V.size → ℝ}
    {p : b.label.ComponentCostPoint P Y 𝔫} (hp : p = e.costPoint hLR Y s φ)
    {Δ : (V.pi n b.label.ord_le).Idx} {κ₁ α₀ α₁ γ₀ : ℝ}
    {Q : PairSpaceParams N V.toCubeSystem G}
    (hY : Y ∈ ρ.treated) (hR : 4 < V.R n) (hs : b.label.Separated)
    (hφ : b.label.AreCutoffs φ) (hΔ : Δ ∈ p.values.outer ∩ b.label.bodyCubes Y 0)
    (hE : e.families.label.HasLocalSources) (hκ : 0 < e.rate)
    (he : ∀ σ ∈ LeftBehindValues.tailTriples b.label ρ.treated Y Δ,
      e.entries.IsExpandedOn hρ e.R s e.centre e.families e.point
        (b.label.pieceRegions ρ.treated (enlarge {Δ}) σ)
        (innerCubes (fun Z : ρ.treated ↦ Z.1)) σ (Real.exp κ₁)
        (p.values.cubeAction Δ (b.label.pieceRegions ρ.treated (enlarge {Δ}) σ)))
    (hα : √N * α₀ ≤ 1 / 2)
    (hq : ∀ σ ∈ LeftBehindValues.tailTriples b.label ρ.treated Y Δ,
      ∀ t ∈ admissibleParams (innerCubes (fun Z : ρ.treated ↦ Z.1)) σ (Real.exp κ₁),
      (hρ.chainArgument hL 𝔫 e.R s e.centre e.families e.entries e.point
        (b.label.pieceRegions ρ.treated (enlarge {Δ}) σ)
        ((b.label.pieceRegions ρ.treated (enlarge {Δ}) σ).parameters t)).pairOn
          ((V.pi n b.label.ord_le).unionSites (enlarge {Δ})) ∈ pairSpace Q n _ α₀ α₁ γ₀) :
    p.values.CubeExpansion ρ.treated Y Δ κ₁
      (6 * ((𝔫.g n ^ 2)⁻¹ + |(𝔫.g (n - 1) ^ 2)⁻¹ - (𝔫.g n ^ 2)⁻¹|) *
        (V.M : ℝ) ^ 4 * (1 / 2) ^ 2) where
  geometry := hρ.pieceGeometry_empty hR (isConn_singleton _).enlarge
  active σ hσ := by
    have hM := 𝔫.toBoundaryParams.eMc_add_two_le
    refine (he σ hσ).readsActiveComponents (Φ := p.values.cubeAction Δ) hE hκ
      (hρ.isReadOn_pieceRegions hR (by omega) _ _) (Real.exp_pos _) ?_
    intro t t' ht
    subst p
    have hcfg : hρ.chainConfig hL 𝔫 e.R s e.centre e.families e.entries e.point
        (b.label.pieceRegions ρ.treated (enlarge {Δ}) σ) t =
        hρ.chainConfig hL 𝔫 e.R s e.centre e.families e.entries e.point
          (b.label.pieceRegions ρ.treated (enlarge {Δ}) σ) t' := congrArg TermArgument.config ht
    simp only [ComponentEvaluation.costPoint, AreSmallOld.leftBehindValues, AreSmallOld.cubeAction,
      hcfg]
  bound σ hσ t ht := by
    subst p
    simp only [ComponentEvaluation.costPoint, AreSmallOld.leftBehindValues, AreSmallOld.cubeAction,
      norm_neg]
    have h := TermArgument.norm_weightedAction_cube_le (Δ := Δ)
      (hρ.abs_invCouplingSq_outer hY hs hφ hΔ 𝔫.g) (hq σ hσ t ht) hα
    exact h

end Label
end CoreLean.WilsonLoop
