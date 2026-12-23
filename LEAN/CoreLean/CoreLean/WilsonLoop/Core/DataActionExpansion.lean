import CoreLean.RetainedCriticalSliceDerivative
import CoreLean.RetainedLandauOperatorsMinimiser
import CoreLean.RetainedUnitLatticeLandau
import CoreLean.WilsonLoop.Core.DataActionBracket
import CoreLean.WilsonLoop.Core.DataActionGradient

/-!
# The expansion of the least action in the layer data

## Main statements

* `dataActionForm_eq_precision_sub` identifies the bracket of Core `eq:data-expansion`
  with the quadratic part of the retained functional on the Dirichlet lift.
* `dataAction_expansion` gives Core `lem:data-action`(iii) from the linearised path.
* `constraintField_single_layer` and `constraintField_top_layer` compute the constraint
  using `def:constraint-field`. A change at scale `j` may enter the endpoint factors
  at scale `j + 1`. The remark after the definition only evaluates rows at scale `j`.
* `dataAction_top_layer` reduces the case of `lem:free-hessian` to the uniform chart
  selection `exists_supported_dataActionSlices` (open).

## Implementation notes

We keep all rows, extending by zero from the inner domain. The full constraint operator
in the slice action uses *all* rows, so the proof of the quadratic identity uses both
the right inverse on the retained rows and vanishing off them. The Taylor orders use
upstream's `PotentialOrders.Order`, a norm estimate in a neighbourhood of zero.

## References

Core, `lem:data-action`(iii), `eq:data-expansion`, `thm:landau-operators`(iv),
`lem:functional`, `prop:potential`, `prop:fixed-points`, `lem:free-hessian`.
-/

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices LatticePaths SeqDom SequenceIndex SequenceAverages SequenceOperators
  BlockFormDirichlet PairConcrete ConcretePairing CompressedInverse SFBounds Filter WalkLocal
  RetainedUnit WilsonLoop PotentialOrders
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
  {γ d B : ℝ} {Bβ : ℝ → ℝ} {Bmix : ℝ → ℝ → ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => (LBond S → Mat)
local notation "logM" => (fun W : Matˣ ↦ LogM (W : Mat))

/-- **The quadratic term on the lift** (Core `eq:data-expansion`). This holds also at
complex rows and a general second entry `J` of the Landau operators. -/
theorem dataActionForm_eq_precision_sub {J : Forms}
    (hOp : RetainedLandauOperatorsAt hG Ω U 0 J γ d B Bβ Bmix)
    (hΩ : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {μ : Rows} (hμ : ∀ c, μ c ∈ G.lieC) (hs : ∀ c ∉ retainedLayerBonds S Ω, μ c = 0) :
    dataActionForm hG Ω U J μ = pairForm1 (aC S) (dirichletH1 hG Ω U J μ)
      ((retainedFluctuationFinePrecision hG Ω U J - constraintOp S (fun _ ↦ True) logM U 1)
        (dirichletH1 hG Ω U J μ)) := by
  set H := dirichletH1 hG Ω U J μ
  obtain ⟨_, hK, hL, _, _, _, hQ, _⟩ := landau_at_zero hG S Ω U J hOp
  have hp : piF1 hG (S.ef ⁻¹' Ω) H = H := P_cinv (piF1_idem hG _) _
  have hq : Qseq S (fun _ ↦ True) logM U H = μ := by
    funext c
    by_cases hc : c ∈ retainedLayerBonds S Ω
    · exact QH1_eq hG S Ω U J hQ μ hμ hs c hc
    rw [hs c hc]
    exact retained_landau_Qseq_zero_off_layer hG Ω hRM
      (retainedFluctuation_wideDom_of_isWide hΩ) U H hp c hc
  rw [dataActionForm, unit_first_term hG S Ω U J hK hL, LinearMap.sub_apply, map_sub]
  apply congrArg₂ (· - ·)
  · unfold retainedFluctuationFinePrecision
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hp, ← CriticalSequence.piF1_symm, hp]
  · rw [pairForm1_symm]
    change _ = pairForm1 (aC S)
      (QseqStar S (fun _ ↦ True) logM U
        (constraintMul S (retainedFunctionalData Ω U J) (Qseq S (fun _ ↦ True) logM U H))) H
    exact ((QseqStar_spec S _ _ _ _ H).trans (by rw [hq, pairLB_symm])).symm

local notation "Lie" => lieForms (n := SequenceAverages.N0 S) hG
local notation "J₀" => current (aC S) hG U

/-- The potential and the nonlinear correction to the lift are of orders three and two
along the path (Core `prop:potential`, `eq:fixed-point-maps`). -/
private theorem correction_orders {a : ℝ} {f : Lie → ℂ} (ha : 0 < a)
    (hf : RetainedPotentialProperties hG a f) (F : Module.End ℂ Forms)
    {A : ℝ → Lie} (hA : Order A 1) :
    Order (fun t ↦ f (A t)) 3 ∧
      Order (fun t ↦ -F (retainedPotentialGradient hG f (A t))) 2 := by
  obtain ⟨C, r, hC, hr, h⟩ := hA
  simp only [pow_one] at h
  have han : AnalyticAt ℂ f 0 := by
    apply hf.1
    change landauValueNorm (S := S) (fun _ ↦ 1) (-1) (0 : Forms) < a
    rw [← retainedLinearisingFineScale_norm, map_zero, norm_zero]
    exact ha
  obtain ⟨h₀, h₁, h₂⟩ := hf.2.2.1
  have hv := order_three_of_jets han h₀ h₁ h₂
  let L := retainedPotentialGradientL (S := S) hG
  let T := LinearMap.toContinuousLinearMap (F : Forms →ₗ[ℂ] Forms)
  have hN := (hv.fderiv_two han).clm L (norm_nonneg L) L.le_opNorm
  have hK := (hN.clm T (norm_nonneg T) T.le_opNorm).neg.comp (g := A) hC hr h
  simp only [L, retainedPotentialGradientL_apply] at hK
  exact ⟨hv.comp hC hr h, hK⟩

omit [NeZero N] in
/-- The cross terms with the order-two correction are cubic. The precision here includes
the subtraction of the constraint operator. -/
private theorem quadratic_remainder (T : Module.End ℂ Forms) {A K : ℝ → Forms}
    (hA : Order A 1) (hK : Order K 2) (H : Forms) :
    Order (fun t ↦ (1 / 2 : ℂ) * (pairForm1 (aC S) (K t) (T (A t)) +
      pairForm1 (aC S) ((t : ℂ) • H) (T (K t)))) 3 := by
  let P := pairL (N := N) (n := SequenceAverages.N0 S) (aC S)
  let L := LinearMap.toContinuousLinearMap (T : Forms →ₗ[ℂ] Forms)
  let c := (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hH : Order (fun t : ℝ ↦ (t : ℂ) • H) 1 := by
    refine ⟨‖H‖, 1, norm_nonneg _, one_pos, fun t _ ↦ ?_⟩
    rw [norm_smul, Complex.norm_real, pow_one, mul_comm]
  have h₁ := hK.bilin (hA.clm L (norm_nonneg L) L.le_opNorm)
    (fun X Y ↦ P X Y) (norm_nonneg P) P.le_opNorm₂
  have h₂ := hH.bilin (hK.clm L (norm_nonneg L) L.le_opNorm)
    (fun X Y ↦ P X Y) (norm_nonneg P) P.le_opNorm₂
  exact (h₁.add h₂).clm c (norm_nonneg c) c.le_opNorm

variable (hG Ω U) in
/-- The input from the critical configuration and the first fixed point in the proof of
Core `lem:data-action`(iii). The path is the *linearised* field `A'_t`. Only a first-order
bound is required of it. The fixed-point equation gives the order-two improvement. -/
structure DataActionSlice (φ : Rows → Forms) (δ μ : Rows) : Prop where
  /-- The inner Dirichlet domain is wide, as in `thm:support`. -/
  wide : S.IsWide Ω
  /-- The collar in `eq:separation` keeps the lift zero off the retained rows. -/
  separation : 2 * S.L ≤ S.R * S.L ^ S.mM
  /-- The Dirichlet operators at the physical current (`thm:landau-operators`). -/
  operators : ∃ (γ d B : ℝ) (Bβ : ℝ → ℝ) (Bmix : ℝ → ℝ → ℝ),
    RetainedLandauOperatorsAt hG Ω U 0 J₀ γ d B Bβ Bmix
  /-- The fluctuation propagator kills the current at a critical base (`thm:critical`(iii)). -/
  critical : retainedFluctuationCovariance hG Ω U J₀ J₀ = 0
  /-- The first equation of `eq:fixed-point-maps` and the reconstruction of `lem:functional`
  along the constraint curve, with the potential bounds of `prop:potential`. -/
  path : ∃ (a : ℝ) (D : Forms → retainedLayerBonds S Ω → Mat) (A : ℝ → Lie),
    let f (X : Lie) := retainedPotentialPi hG Ω U J₀ D X.val
    let F := retainedFluctuationCovariance hG Ω U J₀
    let H := dirichletH1 hG Ω U J₀ μ
    0 < a ∧ RetainedFunctionalAtBackground hG Ω U J₀ a D ∧
    RetainedPotentialProperties hG a f ∧ Order A 1 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ),
      piF1 hG (S.ef ⁻¹' Ω) (A t).val = (A t).val ∧
      landauValueNorm (fun _ ↦ 1) (-1) (A t).val ≤ a ∧
      retainedFunctionalGauge hG Ω U (A t).val = 0 ∧
      (A t).val = -F J₀ - F (retainedPotentialGradient hG f (A t)) + (t : ℂ) • H ∧
      φ (t • δ) = (A t).val - retainedLinearisingHpi hG Ω U J₀ (D (A t).val)

variable {W : Set (Site (SequenceAverages.N0 S))}
  {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}

/-- The full-torus functional computes the supported action increment for a move confined
to the inner domain. This also covers variations on the zeroth layer. -/
private theorem dataAction_of_inner
    (hW : ∀ i j x, ¬PlaqIn W i j x → ∀ b ∈ supportPlaquetteLinks S i j x,
      b.2 ∉ bondsOf (S.ef ⁻¹' Ω) b.1)
    {X : Rows} (hp : piF1 hG (S.ef ⁻¹' Ω) (φ X) = φ X) :
    dataAction W U φ X = action (expMul (aC S) (φ X) U) - action U := by
  classical
  simp only [dataAction, supportActionC, plaquetteAction, action, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hi : PlaqIn W i j x
  · simp [hi]
  have hh := support_plaq_local S (expMul (aC S) (φ X) U) U i j x fun b hb ↦ by
    have h₀ : φ X b.1 b.2 = 0 := by
      rw [← hp]
      simp [piF1, hW i j x hi b hb]
    simp [expMul, h₀]
  simp [hi, actionTerm, hh]

/-- **Expansion along a data line** (Core `lem:data-action`(iii), `eq:data-expansion`)
from the supported slice. The condition on the plaquettes says that every plaquette
meeting a bond of the inner domain lies in the physical support. -/
theorem dataAction_expansion {δ μ : Rows}
    (h : DataActionSlice hG Ω U φ δ μ)
    (hW : ∀ i j x, ¬PlaqIn W i j x → ∀ b ∈ supportPlaquetteLinks S i j x,
      b.2 ∉ bondsOf (S.ef ⁻¹' Ω) b.1)
    (hμ : ∀ c, μ c ∈ G.lieC) (hs : ∀ c ∉ retainedLayerBonds S Ω, μ c = 0) :
    Order (fun t : ℝ ↦ dataAction W U φ (t • δ) -
      ((t : ℂ) * pairForm1 (aC S) (dirichletH1 hG Ω U J₀ μ) J₀ +
        (t : ℂ) ^ 2 / 2 * dataActionForm hG Ω U J₀ μ)) 3 := by
  obtain ⟨γ, d, B, Bβ, Bmix, hOp⟩ := h.operators
  obtain ⟨a, D, A, ha, hf, hv, hA, hpath⟩ := h.path
  let f (X : Lie) := retainedPotentialPi hG Ω U J₀ D X.val
  let F := retainedFluctuationCovariance hG Ω U J₀
  let T := retainedFluctuationFinePrecision hG Ω U J₀
  let Qop := constraintOp S (fun _ ↦ True) logM U 1
  let H := dirichletH1 hG Ω U J₀ μ
  let K (t : ℝ) := -F (retainedPotentialGradient hG f (A t))
  let P := pairForm1 (N := N) (n := SequenceAverages.N0 S) (aC S)
  have hform := dataActionForm_eq_precision_sub (μ := μ) hOp h.wide h.separation hμ hs
  have hlin (t : ℝ) : P (K t) J₀ = 0 := by
    obtain ⟨hi, hk, hl, _⟩ := landau_at_zero hG S Ω U J₀ hOp
    unfold K F P
    rw [map_neg, LinearMap.neg_apply, retainedFluctuationCovariance_symm hG Ω U J₀ hi hk hl,
      h.critical, map_zero, neg_zero]
  obtain ⟨hV, hK⟩ := correction_orders ha hv F hA
  have hX : Order (fun t ↦ (A t).val) 1 := by
    obtain ⟨C, r, hc, hr, hA⟩ := hA
    exact ⟨C, r, hc, hr, hA⟩
  have hrem := (quadratic_remainder (T - Qop) hX hK H).add hV
  obtain ⟨C, r, hc, hr, hbound⟩ := hrem
  obtain ⟨s, hs₀, hball⟩ := Metric.mem_nhds_iff.mp hpath
  refine ⟨C, min r s, hc, lt_min hr hs₀, fun t ht ↦ ?_⟩
  obtain ⟨hp, hn, hg, ht', hφ⟩ := hball (mem_ball_zero_iff.mpr (lt_min_iff.mp ht).2)
  have hφp : piF1 hG (S.ef ⁻¹' Ω) (φ (t • δ)) = φ (t • δ) := by
    rw [hφ, map_sub, hp, retainedDivergence_Hpi_supported]
  have hAt : (A t).val = K t + (t : ℂ) • H := by
    rw [ht', h.critical, neg_zero, zero_sub]
  have hact := retainedCritical_slice_action_expansion_on_domain hG Ω U D hf (A t) hp hn hg
  dsimp only at hact ⊢
  rw [dataAction_of_inner hW hφp, hφ, hact, hform]
  apply le_trans _ (hbound t (lt_min_iff.mp ht).1)
  apply le_of_eq
  congr 1
  dsimp only
  have hkt := hlin t
  unfold P K f at hkt
  rw [hAt]
  simp only [K, H, f, T, Qop, LinearMap.sub_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, map_sub, smul_eq_mul, hkt]
  ring

/-! ### One layer of the physical support -/

omit [NeZero N] in
/-- Every plaquette touching the inner domain lies in the support, by the margin in
Core `thm:support`. -/
private theorem off_inner {Z : Set (Tor (ellT S.L S.mT))} {m R₁ : ℕ}
    (hΩ : Ω = retainedSupportInner S m R₁ Z)
    (i j : Fin 4) (x : Site (SequenceAverages.N0 S)) (hp : ¬PlaqIn (S.ef ⁻¹' Z) i j x)
    (b) (hb : b ∈ supportPlaquetteLinks S i j x) : b.2 ∉ bondsOf (S.ef ⁻¹' Ω) b.1 := by
  intro h
  have ha := a0_pos S
  have hdist : dist (S.ef b.2) (S.ef x) ≤ a0 S := by
    simp only [supportPlaquetteLinks, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact (dist_self _).le.trans ha.le
    · exact support_neighbor_dist S x i
    · exact support_neighbor_dist S x j
    · exact (dist_self _).le.trans ha.le
  have hb' : S.ef b.2 ∈ retainedSupportInner S m R₁ Z := hΩ ▸ h.1
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hb'
  obtain ⟨hc, hby⟩ := Set.mem_iUnion.mp hy
  have hmem (z) (hz : dist (S.ef z) (S.ef x) ≤ 2 * a0 S) : z ∈ S.ef ⁻¹' Z := by
    by_contra hn
    have hfar := hc.2.2 _ hby (S.ef z) hn
    have h₁ : (1 : ℝ) ≤ (S.L : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have hlarge : 21 * a0 S ≤ (21 + 5 * (R₁ : ℝ)) * ((S.L : ℝ) ^ m * a0 S) :=
      mul_le_mul (by simp) (le_mul_of_one_le_left ha.le h₁) ha.le (by positivity)
    rw [dist_comm (S.ef z)] at hz
    linarith only [hfar, hlarge, dist_triangle (S.ef b.2) (S.ef x) (S.ef z), hz, hdist, ha]
  apply hp
  refine ⟨hmem _ (by rw [dist_self]; positivity), hmem _ ?_, hmem _ ?_, hmem _ ?_⟩
  · linarith [support_neighbor_dist S x i]
  · linarith [support_neighbor_dist S x j]
  · refine (dist_triangle _ (S.ef (x + unit _ i)) _).trans ?_
    linarith [support_neighbor_dist S x i, support_neighbor_dist S (x + unit _ i) j]

/-- A direction of Core `lem:data-action`(iii). Both ends must belong to `Γ_j` and to
the inner domain. The row type `LBond` by itself only requires one end at the layer. -/
def IsDataActionDirection (G : GaugeGroup N) (Ω : Set (Tor (ellT S.L S.mT))) (j : ℕ)
    (δ : Rows) : Prop :=
  (∀ c, δ c ∈ G.lie) ∧ ∀ c, δ c ≠ 0 → c.scale = j ∧ c ∈ retainedLayerBonds S Ω ∧
    c.val.2.1 ∈ S.Γ j ∧ S.bend j c.val.2.1 c.val.2.2 ∈ S.Γ j

/-- The first fixed-point path on linear constraint lines (Core `thm:critical`,
`lem:data-action`(iii)), with the principal reconstruction on the same chart.
The latter retains the complex constraint ball of `thm:background-field`, since
the real paths alone give no reconstruction on that ball. -/
def DataActionSlices (hG : G.LieInput) (Ccf : ℝ) : RetainedSupportInnerChartProperty hG :=
  fun T Ω U V D F r ↦
    RetainedSupportInnerPrincipalReconstruction hG Ccf T Ω U V D F r ∧
    ∀ j δ, IsDataActionDirection (S := T) G Ω j δ →
      (∀ᶠ t : ℝ in 𝓝 0, RetainedGauge.constraintField T .mean
        (retainedBackgroundMovedData V (t • δ)) V = t • ((sp T.L T.k j)⁻¹ • δ)) →
      DataActionSlice hG Ω U (retainedSupportedComparisonSolution hG Ω U V D F)
        δ ((sp T.L T.k j)⁻¹ • δ)

/-- Core `eq:data-expansion` on a set of layers. The statement in `lem:data-action`(iii)
takes all layers. The application to `lem:free-hessian` takes the last layer.
We keep the principal reconstruction so that the same chart still gives the
complex-ball conclusion of `RetainedVariationalProblemOnSupportAt.exists_dataAction`. -/
def DataActionExpansionOn (hG : G.LieInput) (R₁ : ℕ) (layers : SeqDom → Set ℕ) (Ccf : ℝ) :
    RetainedSupportInnerChartProperty hG :=
  fun T Ω U V D F r ↦
    RetainedSupportInnerPrincipalReconstruction hG Ccf T Ω U V D F r ∧
    ∀ (Z : Set (Tor (ellT T.L T.mT))) (hΩ : T.IsWide Ω), Ω = retainedSupportInner T T.mM R₁ Z →
    ∀ j ∈ layers T, ∀ δ, IsDataActionDirection (S := T) G Ω j δ →
      let μ := (sp T.L T.k j)⁻¹ • δ
      let J := current (aC T) hG U
      let W := T.ef ⁻¹' Z
      let φ := retainedSupportMovedForm hG W Ω hΩ U V D F
      Order (fun t : ℝ ↦ dataAction W U φ (t • δ) -
        ((t : ℂ) * pairForm1 (aC T) (dirichletH1 hG Ω U J μ) J +
          (t : ℂ) ^ 2 / 2 * dataActionForm hG Ω U J μ)) 3

/-- Transfer the expansion from the inner chart to the supported move. On an inner
line the explicit exterior part vanishes identically (Core `thm:support`). -/
theorem DataActionSlices.expansionOn {Ccf : ℝ} {V : LBond S → Matˣ}
    {D : Forms → retainedLayerBonds S Ω → Mat} {F : Lie → Forms} {r : ℝ}
    (h : DataActionSlices hG Ccf S Ω U V D F r) (R₁ : ℕ) {layers : SeqDom → Set ℕ}
    (hl : ∀ j ∈ layers S, ∀ δ, IsDataActionDirection G Ω j δ →
      ∀ᶠ t : ℝ in 𝓝 0, RetainedGauge.constraintField S .mean
        (retainedBackgroundMovedData V (t • δ)) V = t • ((sp S.L S.k j)⁻¹ • δ)) :
    DataActionExpansionOn hG R₁ layers Ccf S Ω U V D F r := by
  refine ⟨h.1, ?_⟩
  intro Z hΩ he j hj δ hδ μ J W φ
  have hzero (c) (hc : c ∉ retainedLayerBonds S Ω) : δ c = 0 :=
    by_contra fun hn ↦ hc (hδ.2 c hn).2.1
  have hμ (c) : μ c ∈ G.lieC := by
    rw [show μ = (sp S.L S.k j)⁻¹ • δ from rfl, Pi.smul_apply, ← Complex.coe_smul]
    exact G.ofReal_smul_mem_lieC (GaugeGroup.lie_subset_lieC (hδ.1 c)) _
  have hs (c) (hc : c ∉ retainedLayerBonds S Ω) : μ c = 0 := by
    simp [μ, hzero c hc]
  have heq (t : ℝ) : φ (t • δ) = retainedSupportedComparisonSolution hG Ω U V D F (t • δ) :=
    retained_support_moved_form_of_inner_data hG W Ω hΩ U V D F _ fun c hc ↦ by
      simp [hzero c hc.2]
  simp only [dataAction, heq]
  exact dataAction_expansion (h.2 j δ hδ (hl j hj δ hδ)) (off_inner he) hμ hs

open RetainedGauge

/-- The constraint for a change in a single layer (Core `def:constraint-field`,
`lem:data-action`(iii)), away from the following layer. Only the following layer can
read the changed bonds through the block mean factors. -/
theorem constraintField_single_layer {j : ℕ} {X : Rows}
    (hX : ∀ c, c.scale ≠ j → X c = 0) (hx : ‖X‖ < Real.log 2)
    (V : LBond S → Matˣ) (c : LBond S) (hc : c.scale ≠ j + 1) :
    constraintField S .mean (retainedBackgroundMovedData V X) V c =
      (sp S.L S.k j)⁻¹ • X c := by
  have he : expU (0 : Mat) = 1 := Units.ext (by simp)
  have hm (y) : constraintFactor S .mean (retainedBackgroundMovedData V X) V c.scale y = 1 := by
    generalize c.scale = n at hc ⊢
    cases n with
    | zero => rfl
    | succ n =>
      have hl : layerConfig S (retainedBackgroundMovedData V X) n = layerConfig S V n := by
        apply layerConfig_congr_of_layer
        intro b hb
        simp [retainedBackgroundMovedData, hX b (by omega), he]
      simp [constraintFactor, hl, expMeanLog, he, LogM_one]
  have hlog : ‖Complex.I • X c‖ < Real.log 2 := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (norm_le_pi_norm X c).trans_lt hx
  rw [constraintField, hm, hm, inv_one, one_mul, mul_one, retainedBackgroundMovedData,
    mul_inv_cancel_right]
  dsimp only
  rw [expU_val, LogM_exp hlog]
  by_cases hj : c.scale = j
  · rw [← hj, ← Complex.coe_smul, Complex.ofReal_inv, smul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ Complex.I_ne_zero, mul_one]
    rfl
  · rw [hX c hj, smul_zero, smul_zero, smul_zero]

/-- Core `eq:constraint-field` on the last layer, as used in the minimal sequence in
`lem:free-hessian`. Here there is no following layer. -/
theorem constraintField_top_layer {δ : Rows} (hδ : IsDataActionDirection G Ω S.k δ)
    (V : LBond S → Matˣ) :
    ∀ᶠ t : ℝ in 𝓝 0, constraintField S .mean (retainedBackgroundMovedData V (t • δ)) V =
      t • ((sp S.L S.k S.k)⁻¹ • δ) := by
  have ht : ContinuousAt (fun t : ℝ ↦ ‖t • δ‖) 0 := by fun_prop
  filter_upwards [ht.eventually (gt_mem_nhds (a := Real.log 2)
    (by simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2)))] with t hsmall
  have hs (c : LBond S) (hc : c.scale ≠ S.k) : (t • δ) c = 0 := by
    have hz : δ c = 0 := by_contra fun h ↦ hc (hδ.2 c h).1
    simp [hz]
  rw [smul_comm]
  funext c
  exact constraintField_single_layer hs hsmall V c (Nat.ne_of_lt (Nat.lt_succ_of_le c.2.1))

/-! ### Uniform choice of the chart -/

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- The outstanding chart selection in Core `lem:data-action`(iii), `thm:critical` and
`thm:support`. Retain the first fixed-point equation, the Landau operators and the
functional from the construction of the supported chart on the same grid. Upstream's
`RetainedSupportInnerPrincipalReconstruction` only records equality to the reconstruction
for some function `F₁`. Here the constraint is required to be linear along the line.
No assertion about block factors on the next layer is needed for this selection. -/
theorem exists_supported_dataActionSlices (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ (m₁ R₁ R₂ : ℕ) (ρ cBox BBox aV0 aV1 B₃ Cd Cd' δMax Ccf : ℝ),
      2 ≤ m₁ ∧ 21 * L ≤ R₁ ∧ R₁ ≤ R₂ ∧ L * (20 + 5 * R₁) + 6 ≤ R₂ ∧
      0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 2 * B₃ * aV1 ≤ aV0 ∧
      RetainedVariationalProblemOnSupportAt hG L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ (3 / 4) ∧
      1 ≤ Cd ∧ 1 + 4 * Cd ≤ Cd' ∧
      RetainedSupportMovedClosedChartAtScales hG L m₁ R₁ R₂ aV0 aV1 Cd Cd' (3 / 4) δMax
        (DataActionSlices hG Ccf) := by
  sorry

/-- The joint conclusion of Core `lem:data-action` on the top layer, the case in
`lem:free-hessian` and `prop:free-data`. Only the expansion requires the chart selection
above. Parts (i) and (ii) alone are `RetainedVariationalProblemOnSupportAt.exists_dataAction`.
For lower layers `constraintField_single_layer` leaves open the effect on layer `j+1`. -/
theorem dataAction_top_layer (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ (m₁ R₁ R₂ : ℕ) (ρ cBox BBox aV0 aV1 B₃ : ℝ),
      2 ≤ m₁ ∧ 21 * L ≤ R₁ ∧ R₁ ≤ R₂ ∧ L * (20 + 5 * R₁) + 6 ≤ R₂ ∧
      0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 2 * B₃ * aV1 ≤ aV0 ∧
      RetainedVariationalProblemOnSupportAt hG L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ (3 / 4) ∧
      DataActionOnSupports hG L m₁ R₁ R₂ aV0 B₃ (3 / 4)
        (DataActionExpansionOn hG R₁ (fun S ↦ {S.k})) := by
  obtain ⟨m, R₁, R₂, ρ, c, B, a₀, a₁, B₃, Cd, Cd', δMax, Ccf, hm, h₁, h₂, h₃,
    ha₀, ha₁, hb, hsmall, h, hd, hd', hclosed⟩ := exists_supported_dataActionSlices hG hL
  refine ⟨m, R₁, R₂, ρ, c, B, a₀, a₁, B₃, hm, h₁, h₂, h₃, ha₀, ha₁, hb, hsmall, h, ?_⟩
  apply h.exists_dataAction_of_closedChart (by omega) (by omega) (zero_le_one.trans hb)
    (Ccf := Ccf) (δMax := δMax) hd hd'
  obtain ⟨ac, r, C, b, b', d, p, hac, hac', hr, hb, hb', hc, hd, hd', hchart⟩ := hclosed
  refine ⟨ac, r, C, b, b', d, p, hac, hac', hr, hb, hb', hc, hd, hd', ?_⟩
  intro S hSL hm hM hR hp hw W hW T Ω Wf ε hε hεs V U hV hReg hMin U'
  obtain ⟨ht, hΩ, D, F, hmove, hi, hslice, hreal⟩ :=
    hchart S hSL hm hM hR hp hw W hW ε hε hεs V U hV hReg hMin
  refine ⟨ht, hΩ, D, F, hmove, hi, hslice.expansionOn R₁ ?_, hreal⟩
  intro j hj δ hδ
  obtain rfl : j = T.k := hj
  exact constraintField_top_layer hδ V

end CoreLean.RetainedVariational
