module

public import CoreLean.WilsonLoop.Core.BodyFirstField
public import CoreLean.WilsonLoop.Core.BoundaryFieldNumbers
public import CoreLean.WilsonLoop.Core.SecondFieldAtRealPair

/-!
# The first field at a pair of sets — Core, `prop:boundary-fields`

* `BoundaryScale` records the numerical estimates shared by the three fields.
* `MinimiserConstants.IsFreeDataConstants.exists_first_boundary` constructs the first field
  in the frame of a regular argument. It gives `eq:boundary-field-condition` and the estimate
  of the supremum in `eq:first-link-smallness` on the actual setting of the first link.

We use the regular argument of `lem:argument-admissible` and the box estimates of
`prop:first-configuration` as inputs. The power seven allows rotated boxes. For power six
we use the identity rotations of `lem:boundary-field-first`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks Transports
open scoped Label

variable {L N : ℕ} {W : LocalisationWalkConstants L} {B : BoundaryFieldNumbers}

/-- Numerical data at order `n` of `prop:boundary-fields`. The estimates `rooms` and `bounds`
come from `BoundaryFieldNumbers.exists_boundary_constants`. The growth test on the radii is
`StepNumbers.IsAdmissible.radius_le_two_mul`. -/
structure BoundaryScale (B : BoundaryFieldNumbers) (W : LocalisationWalkConstants L)
    (M : ℝ) (n : ℕ) where
  A : ArgumentNumbers
  Cρ : ℝ≥0
  Kt : ℝ≥0
  ρ : ℕ → ℝ
  κ : ℝ
  b : ℝ
  t : ℝ
  τ : ℝ
  q : ℝ
  tΛ : ℝ
  ε : ℝ
  a : ℝ
  d : ℝ
  η : ℝ
  nonneg : ∀ i ≤ n, 0 ≤ ρ i
  growth : ∀ i < n, ρ n ≤ 2 * √((n : ℝ) - i) * ρ i
  hb : b ∈ Set.Icc (0 : ℝ) 1
  move : B.Move Cρ Kt M (ρ n) ε t τ q tΛ η
  rooms : B.Rooms Cρ Kt W.c₁₂ M (ρ n) κ (W.δ / 4 / 2) b
  bounds : B.Bounds Cρ Kt A L (200 * L) W.w W.cE W.c₁₂ κ a d η

namespace BoundaryScale

variable {M : ℝ} {n : ℕ} (S : BoundaryScale B W M n)

/-- The upper bound for the first link in `eq:first-link-smallness`. -/
def link : ℝ := B.link M (S.ρ n) S.ε S.t S.τ S.tΛ

/-- `Mς₃ ≤ K'ϑ₁₂` in `prop:boundary-fields`. -/
theorem mul_link_le : M * S.link ≤ B.first S.Cρ S.Kt * S.η := S.move.mul_link_le

/-- The radius is small by `eq:move-smallness`. -/
theorem radius_le : S.ρ n ≤ S.η :=
  (le_mul_of_one_le_left S.move.radius (one_le_pow₀ S.move.block)).trans S.move.pow_mul_le

/-- The base is small by `eq:move-smallness`. -/
theorem base_le : S.t + S.τ ≤ S.η := by
  have h := le_mul_of_one_le_left (add_nonneg S.move.base S.move.form)
    (one_le_pow₀ S.move.block (n := 2))
  have hx := mul_nonneg (pow_nonneg (zero_le_one.trans S.move.block) 8) S.move.radius
  linarith only [h, hx, S.move.move, S.move.error]

/-- The constraint condition of `lem:boundary-field-first` in Lean's normalisation. -/
theorem first_small {p : ℕ} (hp : p ≤ 8) :
    Real.exp (112 * S.κ) * (6400 * (B.B₈ : ℝ) * M ^ p * S.ε) ≤ W.c₁₂ := by
  rw [mul_assoc (6400 * _)]
  refine le_trans ?_ S.bounds.first
  rw [mul_assoc (6400 * _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (S.move.pow_mul_epsilon_le hp) (by positivity)) (by positivity)

/-- The prefactor in `eq:boundary-field-first` is at most `bρ₀`. -/
theorem first_le {p : ℕ} (hp : p ≤ 8) :
    B.C₃₆ * Real.exp (112 * S.κ - W.δ / 4 / 2 * M) * M ^ p * S.ε ≤ S.b * S.ρ n := by
  have hM := S.move.block
  refine (mul_le_mul_of_nonneg_left S.move.epsilon (by positivity)).trans ?_
  convert mul_le_mul_of_nonneg_right (S.rooms.first_le p hp) S.move.radius using 1
  ring

end BoundaryScale

/-- Changing the walk block size preserves the units, sites and distances of the given
setting (`lem:boundary-field-first`). -/
def LocalisedSetting.reblockGiven {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT}
    {he' : e' ≤ S.mT} (D : LocalisedSetting he R he' R') {w : ℕ} (hw : w ≤ e) :
    LocalisedSetting (hw.trans he) (R * S.L ^ (e - w)) he' R' where
  D := D.D.reblock w hw
  D' := D.D'
  X := D.X
  Y := D.Y
  Ω_subset := D.Ω_subset
  unitCube_subset := D.unitCube_subset

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {r : ℝ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {c₉ B₈ : ℝ}

/-- The first conclusion of `prop:boundary-fields`, uniformly over pairs and domains.
The forms of the argument are those of `lem:argument-admissible`. The pointwise bound on
the move is the consequence of `lem:factor-field`(ii) used here. -/
def MinimiserConstants.SuppliesFirstBoundary (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (c₉ B₈ : ℝ)
    (W : LocalisationWalkConstants L) (c C₃ C₃₆ : ℝ) : Prop :=
  ∀ {B : BoundaryFieldNumbers}, (B.B₈ : ℝ) = B₈ → (B.C₃ : ℝ) = C₃ → (B.C₃₆ : ℝ) = C₃₆ →
    ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
    eMc ≤ C.eM₂ → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {hL : 28 ≤ C.L} {Y₃ Y : Finset (C.pi n ℓ.ord_le).Idx},
    Cubes.IsUnionOfComponents 𝒳 Y₃ → Cubes.IsUnionOfComponents 𝒳 Y →
    (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₃) ⊆
      (C.pi n ℓ.ord_le).unionSites Y →
    ∀ (S : BoundaryScale B W C.M n), S.d ≤ c → 0 < S.ε →
    (C.M : ℝ) ^ 16 * S.ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * S.ε ≤ c →
    ∀ {hw : W.w ≤ C.eM}
      {E : ParameterFamilies newWalkSeq[h𝒳, hL, hw].toSeqDom hG C.eM n S.κ},
    W.IsSupplied (W.c₁₂ * Real.exp (-(112 * S.κ))) E → S.A.Supplies hG C.L →
    S.A.IsWalkFor (h𝒳.chainNewSeq hL) n (200 * L) W.w →
    ∀ {s₃ : (C.pi n ℓ.ord_le).Idx → ℂ},
    CubeSystem.IsCubeParameters S.κ (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y)
      (Cubes.shrink 1 Y) s₃ →
    ∀ {ν : FlowNumbers} {Z : ℓ.ChainCentre G} {α γ : ℝ} {A' : Form1 N C.size}
      {Q : PairOn N ((C.pi n ℓ.ord_le).unionSites Y)} {J : SecondEntryForms N C.size},
    1 / 2 ≤ ν.βd → ν.βd < 1 → 0 ≤ ν.rate → α ≤ 2 * (S.Cρ : ℝ) * S.ρ n → 0 ≤ γ → γ ≤ S.ρ n →
    (h𝒳.chainNewSeq hL).IsRegularArgument hG n ν.βd S.t α γ
      ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y) ∪
        siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₃) (9 * (C.L ^ eMc * C.L ^ n)))
      Q (SupportField.restrict _ Z.base) A' J →
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {ρ B₆ : ℝ}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G},
    ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ S.ε Y Z.base A' z →
    ∀ p : ℕ, 6 ≤ p → p ≤ 8 → (p = 6 → ∀ X ∈ 𝒳, X ⊆ Y → R X = 1) →
    ∀ {F : PairFrame N C.size},
    F = Q.frame (C.spacing 0) J ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) →
    ∀ {H : Form1 N C.size}, H = h𝒳.firstField hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Y s₃ E F →
    newWalkSeq[h𝒳, hL, hw].IsCubeFieldDefined E (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y)
      s₃ F (Cubes.shrink 1 Y) ∧
    newWalkSeq[h𝒳, hL, hw].IsSmallCubeData E (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y)
      s₃ F 1 (h𝒳.firstFieldRows hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z hw F.pairConfig) ∧
    (∀ μ x, H μ x ∈ G.lieC) ∧
    (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).IsBoundarySmall
      E.β Z.base.toConfig H ((C.pi n ℓ.ord_le).unionSites Y₃)
        (7 * (C.L ^ eMc * C.L ^ n)) n S.b S.ρ ∧
    ∀ 𝔄 : Form1 N C.size,
    (∀ y ∈ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).plusSites,
      unitNorm ((SupportField.restrict
        ((C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₃))
          Z.base).extend 1).toConfig 𝔄 ((h𝒳.chainNewSeq hL).spacingAt y) y ≤ S.ρ n) →
    h𝒳.IsSourceBound hL 𝔫 ν Y₃ Z 𝔄 H (2 * S.ρ n) ∧ C.M * S.link ≤ B.first S.Cρ S.Kt * S.η

/-- **The first field and its contribution to the first link** (Core,
`prop:boundary-fields`). The constants are uniform in the operation, the pair and the domains. -/
theorem MinimiserConstants.IsFreeDataConstants.exists_first_boundary
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (W : LocalisationWalkConstants L) :
    ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₃₆ ≥ (0 : ℝ),
      K.SuppliesFirstBoundary hr hG eMc c₉ B₈ W c C₃ C₃₆ := by
  obtain ⟨c, hc₀, C₃, hC₃, H⟩ := hc.exists_firstField_boundary
  obtain ⟨C₃₆, hC₃₆, H⟩ := H W.C₁₉ (W.δ / 4) W.C₁₉_nonneg
  refine ⟨c, hc₀, C₃, hC₃, C₃₆, hC₃₆, ?_⟩
  intro B hB _ h36 C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y₃ Y hY₃ hY hsub S hd hε h16 h5 hw E hE hA hwalk
    s₃ hs ν Z α γ A' Q J hβ hβ' hδ hα hγ hγ' harg R ρ B₆ z hbox p hp hp' hpR F hF H₃ hH₃
  subst F H₃
  obtain rfl := h𝔫.L_eq
  have ht := (le_add_of_nonneg_right S.move.form).trans S.base_le
  have hα' := hα.trans (mul_le_mul_of_nonneg_left S.radius_le (by positivity))
  have hsm := S.bounds.argument S.t α γ ht hα' (hγ'.trans S.radius_le)
  have hEA := S.A.admitsArguments_of_isSupplied hE hwalk
    (mul_pos W.c₁₂_pos (Real.exp_pos _)) hβ hβ' S.move.base hγ hsm
  have hdef := hA.isCubeFieldDefined le_rfl hEA hs
    (h𝒳.chainFieldCentre_subset.trans (Label.labelFieldCentre_subset_shrink hY))
    (CubeGrid.unionSites_mono (Cubes.enlargeIter_shrink_subset 1 _))
    { harg with
      form_le := fun x hx ↦ harg.form_le x (mem_union_left _ hx)
      grad_le := fun x hx ↦ harg.grad_le x (mem_union_left _ hx) }
  have he : eMc + 2 ≤ C.eM := (Nat.add_le_add_right hM₂ 2).trans C.eM₂_add_two_le
  have hover := DomainSeq.IsRegularArgument.isArgumentOver (h𝒳 := h𝒳) (hL := hL) he hsub
    (hG := hG) (βd := ν.βd) (t := S.t) (α := α) (γ₀ := γ) (q := Q) (U₀ := Z.base)
    (A' := A') (F := J) { harg with
      form_le := fun x hx ↦ harg.form_le x (mem_union_right _ hx)
      grad_le := fun x hx ↦ harg.grad_le x (mem_union_right _ hx) }
    ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y))
  obtain ⟨hsmall, hdec⟩ := H C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL _ _ hY₃ hY hsub _ hw _ E hE.C₁₉_eq
    hE.θ_eq (by rw [hE.β_eq]; norm_num) S.rooms.distance _ hε h16 h5 Z.base _ _ _ _ hover
    S.move.base (ht.trans (S.bounds.base.trans hd)) (hα'.trans S.bounds.size) s₃ hdef R ρ B₆ z
    hbox p hp hpR 1 le_rfl (by rw [one_mul, hE.c₁₂_eq, ← hB]; exact S.first_small hp')
  set D := h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)
  have h := (hdec _ _ _ (D.reblockGiven hw) rfl).1
  have hr := S.first_le hp'
  rw [h36] at hr
  refine ⟨hdef, hsmall, fun μ x ↦ ?_, h.isBoundarySmall
    (Label.AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL)) S.growth S.nonneg S.hb.1 hr,
    fun 𝔄 h𝔄 ↦ ⟨?_, S.mul_link_le⟩⟩
  · exact DomainSeq.paramCubeField_mem_lieC (fun _ _ ↦ one_mem _) μ x
  intro x _
  obtain rfl := h𝔫.eMc_eq
  have hne : siteNbhd D.Y 2 ⊆ D.X := by
    refine (siteNbhd_mono subset_rfl ?_).trans ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _)
    rw [mul_one]
    exact (Nat.le_mul_of_pos_right 2 (Nat.pow_pos C.L_pos)).trans
      (𝔫.toBoundaryParams.two_mul_le_pi_side hL ℓ.ord_le)
  have hn := h.unitNormOn_boundarySites_le (𝔖 := D) (by positivity) hδ (fun _ _ _ ↦ rfl)
    (SupportField.eqOnBondsIn_toConfig_extend_restrict D.X Z.base 1) hne x
  rw [two_mul]
  exact add_le_add (LocalisedSetting.weightedUnitNorm_le_of_unitNorm_le hδ S.move.radius h𝔄 x)
    (hn.trans (hr.trans (mul_le_of_le_one_left S.move.radius S.hb.2)))

end CoreLean.WilsonLoop
