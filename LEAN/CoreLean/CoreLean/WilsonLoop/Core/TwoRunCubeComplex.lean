module

public import CoreLean.ParamFieldH
public import CoreLean.WilsonLoop.Core.ArtefactIncrementBound
public import CoreLean.WilsonLoop.Core.CubeAction
public import CoreLean.WilsonLoop.Core.LocalisedArtefactStepCube
public import CoreLean.WilsonLoop.Core.PhiBoxLayers
public import CoreLean.WilsonLoop.Core.SequenceBlockOperatorOne
public import CoreLean.WilsonLoop.Core.TwoRunFieldA
public import CoreLean.WilsonLoop.Core.TwoRunRemainderAbstract
public import CoreLean.WilsonLoop.Core.WalkParametersHolomorphy
import CoreLean.WilsonLoop.Core.ParameterFieldDecay

/-!
# The functions of the cubes of two runs at complex arguments

The functions `f_□(s; 𝔟)` of the cubes of the two runs are bounded by `C M⁴` and holomorphic in the
parameters and the data.  So a bound of their difference at real arguments continues to complex
arguments, with the power `θ_c`, by the lemma of the two constants on a product of two balls.

## Main definitions

* `scaledData`: the data on the rows of a set `Z` with values in `𝔤ᶜ`, from matrices in the units
  of the layers.

## Main statements

* `norm_phiBox_cubeZeta_le`: on a sequence with one layer, `|Φ_□(𝐀)| ≤ 16 L¹² M⁴` for a small `𝐀`,
  if the plaquettes near the support of `𝐀` are small.
* `ParameterFamilies.IsDefinedAt.analyticAt_solution`,
  `ParameterFamilies.IsDefinedAt.analyticAt_cubeAction`: `𝓗(s; 𝔟)` and `f_□(s; 𝔟)` are holomorphic
  in the parameters and the data.
* `TwoRunStep.exists_norm_cubeAction_le`: `|f_□| ≤ C M⁴` for both runs, at complex arguments.
* `TwoRunStep.norm_cubeAction_sub_le_of_real`: the continuation from real to complex arguments.

## Implementation notes

* The continuation needs a complex vector space of data with a conjugation.  It is the space of all
  matrices on the rows of `Z(σ)`, which `scaledData` projects to `𝔤ᶜ`; the projection commutes with
  the conjugation, so Hermitian matrices give data in `𝔤`.  It costs the factor `√N` in the radius.
* The parameters have the closed polydisc of the radius `e^{κ₁}` in a step.  The functions are
  holomorphic beyond it, because the families are defined up to `κ' > κ₁`.

## References

* Supplement `prop:two-run-remainder`(iii), `lem:two-constants-real`, `lem:average-curvature`.
* Core `prop:parameter-field`(iii), the proof of `lem:remainder-local`, `def:step-cubes`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies LatticePaths StepCubes

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The cube function on a sequence with one layer -/

section CubeFunction

/-- **The cube function with a smaller weight**: the sites where the form vanishes on the bonds of
all plaquettes do not contribute to `Φ_□` (Core, the proof of `lem:remainder-local`). -/
theorem phiBox_eq_of_weight_eq {n : ℕ} [NeZero n] {ζ ζ' : Site n → ℝ} {A : Form1 N n}
    (h : ∀ x, ζ x ≠ ζ' x → ∀ μ, A μ x = 0 ∧ ∀ ν, A μ (x + unit n ν) = 0) (U : Config N n) (η : ℝ) :
    DirectAction.phiBox ζ U η A = DirectAction.phiBox ζ' U η A := by
  have h₀ : DirectAction.phiBox (ζ - ζ') U η A = 0 := by
    rw [← DirectAction.phiBox_zero (ζ - ζ') U η]
    exact DirectAction.phiBox_congr_or _ U U η A 0 fun x hx μ ν _ ↦
      have H := h x (sub_ne_zero.1 hx)
      Or.inr ⟨⟨(H μ).1, (H ν).2 μ, (H μ).2 ν, (H ν).1⟩, rfl, rfl, rfl, rfl⟩
  have hadd (V : Config N n) : actionW (ζ - ζ') V = actionW ζ V - actionW ζ' V := by
    simp only [actionW, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦
      Finset.sum_congr rfl fun ν _ ↦ ?_
    split_ifs <;> simp [sub_mul]
  rw [DirectAction.phiBox, hadd, hadd] at h₀
  rw [DirectAction.phiBox, DirectAction.phiBox]
  linear_combination h₀

variable {S : SeqDom}

/-- **The support of `ζ_□` has at most `(2M a_n/a₀)⁴` sites**, `M = L^m` (Core `def:step-cubes`),
for the cubes of the parameters. -/
theorem card_cubeZeta_support_le {m n q : ℕ} (hmn : 1 ≤ m + n) (k : Fin 4 → Fin q) :
    Finset.card {x : Site (SequenceAverages.N0 S) |
      cubeZeta (ellT S.L S.mT) (piSide (S := S) m n) k (S.ef x) ≠ 0} ≤ (2 * S.L ^ (m + n)) ^ 4 := by
  classical
  set P := S.L ^ (m + n) with hP
  have hP₃ : (3 : ℝ) ≤ P := by
    exact_mod_cast S.three_le_L.trans (Nat.le_self_pow (by omega) _)
  have ha := a0_pos S
  have hs : piSide (S := S) m n = P * a0 S := by
    rw [piSide_eq_sp, hP, sp]
    push_cast
    rfl
  let I (μ : Fin 4) : Finset ℤ := Finset.Icc ⌈(P : ℝ) * ((k μ : ℕ) + 1 / 2) - 2 / 3 * P⌉
    ⌊(P : ℝ) * ((k μ : ℕ) + 1 / 2) + 2 / 3 * P⌋
  have hI (μ : Fin 4) : (I μ).card ≤ 2 * P := by
    have h₁ := Int.floor_le ((P : ℝ) * ((k μ : ℕ) + 1 / 2) + 2 / 3 * P)
    have h₂ := Int.le_ceil ((P : ℝ) * ((k μ : ℕ) + 1 / 2) - 2 / 3 * P)
    rw [Int.card_Icc, Int.toNat_le]
    have h : ((⌊(P : ℝ) * ((k μ : ℕ) + 1 / 2) + 2 / 3 * P⌋ + 1 -
        ⌈(P : ℝ) * ((k μ : ℕ) + 1 / 2) - 2 / 3 * P⌉ : ℤ) : ℝ) ≤ ((2 * P : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast h
  have hsub : ({x : Site (SequenceAverages.N0 S) |
      cubeZeta (ellT S.L S.mT) (piSide (S := S) m n) k (S.ef x) ≠ 0} : Finset _) ⊆
      Fintype.piFinset fun μ ↦ (I μ).image fun j : ℤ ↦ (j : ZMod (SequenceAverages.N0 S)) := by
    intro x hx
    refine Fintype.mem_piFinset.2 fun μ ↦ ?_
    obtain ⟨j, hj, hle⟩ := exists_int_abs_sub_le_of_cubeZeta_ne_zero (a := a0 S)
      (ellT_eq_N S.Lpos (SequenceAverages.N0_eq S)) (hs ▸ by positivity) k x
      (Finset.mem_filter.1 hx).2 μ
    refine Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ?_, hj⟩
    have h : |(j : ℝ) - P * ((k μ : ℕ) + 1 / 2)| ≤ 2 / 3 * P := by
      refine le_of_mul_le_mul_left ?_ ha
      rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha]
      rw [hs] at hle
      refine (congrArg _ ?_).trans_le (hle.trans_eq ?_) <;> ring
    obtain ⟨h₁, h₂⟩ := abs_le.1 h
    exact ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  refine (Finset.prod_le_prod fun μ _ ↦ Finset.card_image_le.trans (hI μ)).trans_eq ?_
  simp

/-- **The bound of a cube function on a sequence with one layer** (Core, the proof of
`lem:remainder-local`): let all sites have the scale `n`, and let the form `𝐀` be small in the norm
`‖·‖_{1,β}`.  If the transports and the plaquettes at the sites within `a₀` of the support of `𝐀`
are bounded, the latter by `α (a₀/a_n)²`, then `|Φ_□(𝐀)| ≤ 16 L¹² M⁴`, `M = L^m`. -/
theorem norm_phiBox_cubeZeta_le [NeZero N] {m n q : ℕ} (hM : 12 ≤ S.L ^ S.mM)
    (hR : 12 * S.L ≤ S.R) (hΩ : S.Ω n = Set.univ) (hΩ' : S.Ω (n + 1) = ∅) (hmn : 1 ≤ m + n)
    (k : Fin 4 → Fin q) {U : Config N (SequenceAverages.N0 S)}
    {A : Form1 N (SequenceAverages.N0 S)} {α β : ℝ} (hα : 0 ≤ α) (hsm : Real.sqrt N * α ≤ 1 / 512)
    (hA : retainedTripleResponseNorm U (fun _ ↦ 1) β A ≤ 1 / 4096)
    (hU : ∀ x, (∃ κ z, A κ z ≠ 0 ∧ dist (S.ef x) (S.ef z) ≤ a0 S) → ∀ μ ν : Fin 4, μ < ν →
      (∀ Z : Mat, ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖) ∧ (∀ Z : Mat, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖) ∧
      hs (((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤
        α * (a0 S / sp S.L S.k n) ^ 2) :
    ‖DirectAction.phiBox (fun x ↦ cubeZeta (ellT S.L S.mT) (piSide (S := S) m n) k (S.ef x)) U
      (a0 S) A‖ ≤ 16 * (S.L : ℝ) ^ 12 * ((S.L : ℝ) ^ m) ^ 4 := by
  classical
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRM : 12 * S.L * 12 ≤ S.R * S.L ^ S.mM := Nat.mul_le_mul hR hM
  have hLpos := S.Lpos
  have hsc (x : Site (SequenceAverages.N0 S)) := sc_eq_of_single_layer hΩ hΩ' x
  set ζ : Site (SequenceAverages.N0 S) → ℝ :=
    fun x ↦ cubeZeta (ellT S.L S.mT) (piSide (S := S) m n) k (S.ef x) with hζ
  -- the weight on the sites near the support of the form
  let ζ' : Site (SequenceAverages.N0 S) → ℝ := fun x ↦
    if ∃ κ z, A κ z ≠ 0 ∧ dist (S.ef x) (S.ef z) ≤ a0 S then ζ x else 0
  have hζ' : ∀ x, 0 ≤ ζ' x ∧ ζ' x ≤ 1 := fun x ↦ by
    unfold ζ'
    split_ifs
    · exact ⟨cubeZeta_nonneg _ _ _ _, cubeZeta_le_one _ _ _ _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  rw [phiBox_eq_of_weight_eq (ζ' := ζ') fun x hx μ ↦ ?_]
  swap
  · have hx' : ¬ ∃ κ z, A κ z ≠ 0 ∧ dist (S.ef x) (S.ef z) ≤ a0 S := fun h ↦
      hx (ite_eq_left h).symm
    push Not at hx'
    have h₀ (z) (hz : dist (S.ef x) (S.ef z) ≤ a0 S) : A μ z = 0 := by
      by_contra h
      exact (hx' μ z h).not_ge hz
    exact ⟨h₀ x (by rw [dist_self]; exact (a0_pos S).le), fun ν ↦
      h₀ _ (by rw [dist_comm]; exact WalkFamilies.dist_ef_add_unit x ν)⟩
  have hunit (x) : (a0 S / sp S.L S.k n) ^ 2 ≤ (a0 S / plaqUnit (S := S) x) ^ 2 := by
    have h₁ := plaqUnit_eq_sp (S := S) x
    have h₂ : plaqUnit (S := S) x ≤ sp S.L S.k n := by
      rw [h₁, hsc]
      exact S.sp_mono (Nat.sub_le _ _)
    have h₃ : 0 < plaqUnit (S := S) x := h₁ ▸ Lattices.sp_pos S.Lpos _
    have := (a0_pos S).le
    have h₄ := Lattices.sp_pos (k := S.k) S.Lpos n
    gcongr
  have key := phiBox_sub_le_card_mul_of_yNorm (S := S) (by exact_mod_cast (by omega))
    (by omega) n (fun x ↦ (hsc x).le) U β 0 A ζ' hζ' (ρ := 1 / 512) (α := α) (η₀ := 5 / 2048)
    (ω := ((S.L : ℝ) ^ 8)⁻¹) (by norm_num) le_rfl hα hsm (by norm_num) (by norm_num)
    (by positivity) (inv_mul_cancel₀ (by positivity)).le (fun y ↦ by rw [yNorm_zero]; norm_num)
    (fun y ↦ by
      have h := yNorm_le_response U β A (w := fun _ ↦ 1) (fun _ ↦ one_pos) y
      rw [hsc, Nat.sub_self, Nat.zero_sub, pow_zero]
      linarith)
    fun x hx μ ν hμν ↦ by
      have hx' : ∃ κ z, A κ z ≠ 0 ∧ dist (S.ef x) (S.ef z) ≤ a0 S := by
        by_contra h
        exact hx (ite_eq_right h)
      obtain ⟨h₁, h₂, h₃⟩ := hU x hx' μ ν hμν
      exact ⟨h₁, h₂, h₃.trans (mul_le_mul_of_nonneg_left (hunit x) hα)⟩
  rw [zero_add, DirectAction.phiBox_zero, sub_zero] at key
  refine key.trans ?_
  have hcard : ((Finset.card {x | ζ' x ≠ 0} : ℕ) : ℝ) ≤ (2 * (S.L : ℝ) ^ (m + n)) ^ 4 := by
    have h : Finset.card {x | ζ' x ≠ 0} ≤ Finset.card {x | ζ x ≠ 0} := by
      refine Finset.card_le_card (Finset.monotone_filter_right _ fun x _ hx h ↦ hx ?_)
      simp [ζ', h]
    exact_mod_cast h.trans (card_cubeZeta_support_le hmn k)
  have hc : 252 * (Real.sqrt N * α + 10 * (1 / 512)) * (5 / 2048 / 5) ≤ 1 := by linarith
  calc _ ≤ (2 * (S.L : ℝ) ^ (m + n)) ^ 4 * (1 * (S.L : ℝ) ^ 12 / (S.L : ℝ) ^ (4 * n)) := by
        gcongr
    _ = _ := by
        rw [pow_add, pow_mul' _ 4 n]
        field_simp
        ring

end CubeFunction

/-! ### The holomorphy in the parameters and the data -/

section Holomorphy

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
  {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {Φ : Quad T N}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {τ : W →L[ℂ] (σ → ℂ)} {χ : W →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ)} {w₀ : W}

theorem extendParam_restrict_self (t : σ → ℂ) : (fun c : σ ↦ extendParam σ t c) = t :=
  funext fun c ↦ extendParam_of_mem t c.prop

/-- **The function `𝓗(s; 𝔟)` is holomorphic in the parameters and the data** (Core
`prop:parameter-field`(iii)), for parameters and data which are linear in a variable `w`, at a fixed
quadruple. -/
theorem ParameterFamilies.IsDefinedAt.analyticAt_solution
    (h : E.IsDefinedAt Yc σ (extendParam σ (τ w₀)) Φ) (h𝔟 : E.IsSmallData Yc σ 1 (χ w₀)) :
    AnalyticAt ℂ (fun w ↦ E.solution Yc σ (extendParam σ (τ w)) Φ (χ w)) w₀ := by
  have hc := E.pf Yc σ h.cells Φ.U (fun c ↦ extendParam σ (τ w₀) c) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  have key := (hc h.adm fun c ↦ h.norm_lt c c.prop).2.2.1 W τ 0 ((rowsOfL _).comp χ)
    (fun w ↦ by simpa using h.lie) (fun w ↦ by simpa using h.skew) (rowsOf _ (χ w₀))
    (fun c ↦ h𝔟.mem _ c.prop) (by simpa using h𝔟.le)
  have hsub : AnalyticAt ℂ (fun w ↦ w - w₀) w₀ := analyticAt_id.sub analyticAt_const
  have key' := AnalyticAt.comp_of_eq key hsub (sub_self w₀)
  refine key'.congr (Filter.Eventually.of_forall fun w ↦ ?_)
  have hτ : τ w₀ + τ (w - w₀) = τ w := by rw [← map_add, add_sub_cancel]
  have hχ : rowsOf (ZSigma E.hD m n Yc σ) (χ w₀) + (rowsOfL _).comp χ (w - w₀) =
      rowsOf (ZSigma E.hD m n Yc σ) (χ w) := by
    change rowsOfL _ (χ w₀) + rowsOfL _ (χ (w - w₀)) = rowsOfL _ (χ w)
    rw [← map_add, ← map_add, add_sub_cancel]
  simp only [Function.comp_apply, extendParam_restrict_self, hτ, hχ, zero_apply, add_zero,
    Quad.move_zero_eq]
  rw [ParameterFamilies.solution, ParameterFamilies.sourceSolution, extendParam_restrict_self,
    paramField_eq_src, ParameterFamilies.force, ParameterFamilies.operators,
    extendParam_restrict_self]
  rfl

/-- **The function `f_□(s; 𝔟)` of a cube is holomorphic in the parameters and the data** (Core, the
proof of `lem:remainder-local`). -/
theorem ParameterFamilies.IsDefinedAt.analyticAt_cubeAction
    (h : E.IsDefinedAt Yc σ (extendParam σ (τ w₀)) Φ) (h𝔟 : E.IsSmallData Yc σ 1 (χ w₀))
    {q : ℕ} (k : Fin 4 → Fin q) :
    AnalyticAt ℂ (fun w ↦ E.cubeAction Yc σ (extendParam σ (τ w)) Φ k (χ w)) w₀ :=
  (DirectAction.analyticAt_phiBox _ Φ.U (a0 T) _).comp
    (f := fun w ↦ (E.solution Yc σ (extendParam σ (τ w)) Φ (χ w)).val)
    (((retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)).subtypeL.analyticAt _).comp
      (h.analyticAt_solution h𝔟))

omit [FiniteDimensional ℂ W] in
/-- The function `f_□(s; 𝔟)` reads the parameters on `σ` only. -/
theorem ParameterFamilies.cubeAction_extendParam (s : Tor (ellT T.L T.mT) → ℂ) {q : ℕ}
    (k : Fin 4 → Fin q) (𝔟 : LBond T → Mat) :
    E.cubeAction Yc σ (extendParam σ fun c ↦ s c) Φ k 𝔟 = E.cubeAction Yc σ s Φ k 𝔟 := by
  simp only [ParameterFamilies.cubeAction, ParameterFamilies.solution,
    ParameterFamilies.sourceSolution, ParameterFamilies.force, ParameterFamilies.operators,
    extendParam_restrict_self]

end Holomorphy

/-! ### The data in the units of the layers -/

section ScaledData

variable {G : GaugeGroup N} {S : SeqDom} {Z : Set (Tor (ellT S.L S.mT))}

variable (Z) in
/-- **The data with values in `𝔤ᶜ` from matrices in the units of the layers**: `a_c⁻¹ π(u_c)` at the
bonds `c` which begin in `Z`, and zero at the others, with the projection `π` onto `𝔤ᶜ`
(Core `def:group`(iii)). -/
def scaledData (hG : G.LieInput) :
    (retainedTripleSetRows (S := S) Z → Mat) →L[ℂ] (LBond S → Mat) :=
  LinearMap.toContinuousLinearMap (extRowsL Z ∘ₗ
    LinearMap.pi fun c ↦ ((c.val.ac : ℂ)⁻¹ • SequenceOperators.piProjL hG) ∘ₗ LinearMap.proj c)

variable {hG : G.LieInput} {u : retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ}
  {c : LBond S}

theorem scaledData_apply (hc : c.1.2.1 ∈ Z) :
    scaledData Z hG u c = (c.ac : ℂ)⁻¹ • piProj hG (u ⟨c, hc⟩) :=
  dite_eq_left hc

theorem scaledData_mem_lieC (hc : c.1.2.1 ∈ Z) : scaledData Z hG u c ∈ G.lieC := by
  rw [scaledData_apply hc]
  exact (G.lieCSubmodule hG).smul_mem _ (proj_mem hG _)

/-- Self-adjoint matrices give data with values in `𝔤`. -/
theorem scaledData_mem_lie (hu : IsSelfAdjoint u) (hc : c.1.2.1 ∈ Z) :
    scaledData Z hG u c ∈ G.lie := by
  rw [scaledData_apply hc, ← Complex.ofReal_inv]
  exact G.smul_mem_lie (proj_mem_lie hG (congrFun hu ⟨c, hc⟩)) _

variable [NeZero N]

/-- The norm of the data is at most `√N` times that of the matrices. -/
theorem layerNorm_scaledData_le :
    retainedTripleSetLayerNorm Z (fun _ ↦ 1) (rowsOf Z (scaledData Z hG u)) ≤
      Real.sqrt N * ‖u‖ := by
  refine ParameterFamilies.layerNorm_rowsOf_le Z (by positivity) fun c hc ↦ ?_
  rw [scaledData_apply hc, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg c.ac_pos.le,
    mul_inv_cancel_left₀ c.ac_pos.ne']
  exact (opNorm_proj_le hG _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u _)
    (Real.sqrt_nonneg _))

/-- Data with values in `𝔤ᶜ` on `Z` come from matrices of the same norm. -/
theorem exists_scaledData_eq (hG : G.LieInput) {𝔟 : LBond S → Mat}
    (h𝔟 : ∀ c, c.1.2.1 ∈ Z → 𝔟 c ∈ G.lieC) :
    ∃ u : retainedTripleSetRows (S := S) Z → Mat,
      ‖u‖ ≤ retainedTripleSetLayerNorm Z (fun _ ↦ 1) (rowsOf Z 𝔟) ∧
      ∀ c, c.1.2.1 ∈ Z → scaledData Z hG u c = 𝔟 c := by
  have h₀ : 0 ≤ retainedTripleSetLayerNorm Z (fun _ ↦ 1) (rowsOf Z 𝔟) :=
    retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _
  refine ⟨fun c ↦ (c.val.ac : ℂ) • 𝔟 c.val, (pi_norm_le_iff_of_nonneg h₀).2 fun c ↦ ?_,
    fun c hc ↦ ?_⟩
  · have h := (retainedTripleSetLayerNorm_le Z (fun _ ↦ 1) (rowsOf Z 𝔟) h₀).1 le_rfl c
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg c.val.ac_pos.le]
    simpa [retainedAverageLayerWeight, rowsOf] using h
  · rw [scaledData_apply hc, proj_smul, RelativeAverage.piProj_self hG (h𝔟 c hc), smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 c.ac_pos.ne'), one_smul]

end ScaledData

/-! ### The functions of the cubes of the two runs -/

namespace TwoRunStep

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

section Plaquettes

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- The plaquettes of run B which begin in the enlargement of `Z(σ)` are at most
`α (a_{-1}/a_n)²` (Supplement `def:two-run-step`(iv)). -/
theorem IsParameter.hs_plaq_quadB_le (hs : T.IsParameter Yc σ s)
    {x : Site (SequenceAverages.N0 T.shift.fine)}
    (hx : T.shift.fine.ef x ∈ retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ))
    (μ μ' : Fin 4) :
    CoreLean.hs (((plaq T.quadB.U μ μ' x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤
      T.α * (a0 T.shift.fine / T.spacing) ^ 2 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_sitesB_of_mem_enlargement hx).1 μ μ'
  exact T.curvature μ μ' x ⟨hs.region_subset h₁, hs.region_subset h₂, hs.region_subset h₃,
    hs.region_subset h₄⟩

end Plaquettes

variable (hG ν) in
/-- **The averaged configuration near `Z(σ)`** (Supplement `lem:average-curvature`): for
`α + γ ≤ c`, at the plaquettes of run A which begin in the enlargement of `Z(σ)`, `Ũ` has values in
`G` on the bonds at the first corner, and is at most `2α (a₀/a_n)²` on the plaquette. -/
theorem exists_hs_plaq_quadA_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ x, T.A.ef x ∈ retainedTripleSetEnlargement (S := T.A) (T.zA Yc σ) →
      ∀ μ μ' : Fin 4, μ < μ' → T.quadA.U μ x ∈ G.carrier ∧ T.quadA.U μ' x ∈ G.carrier ∧
        CoreLean.hs (((plaq T.quadA.U μ μ' x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤
          2 * T.α * (a0 T.A / T.spacing) ^ 2 := by
  have := RetainedUnit.compactSpace_carrier G hGc
  by_cases hν : 1 ≤ (ν.L - 1) / 2
  swap
  · refine ⟨1, one_pos, fun T ↦ absurd ?_ hν⟩
    have := T.twelve_le_L
    have := T.L_eq
    omega
  obtain ⟨c, _, _, _, hc, -, H⟩ := exists_increment_coarse_bounds (h := (ν.L - 1) / 2) hG hν
  refine ⟨c, hc, fun T hT Yc σ s hs x hx μ μ' hμ ↦ ?_⟩
  have hS : (ν.L - 1) / 2 = hS T.A := by rw [SequenceAverages.hS, T.L_eq]
  rw [hS] at H
  obtain ⟨y, rfl⟩ : ∃ y : Site (nn (SequenceAverages.hS T.A) T.A.mT (T.A.k + 1) 1),
      y.cast (nn_succ_succ (SequenceAverages.hS T.A) T.A.mT T.A.k 0) = x :=
    (Site.castEquiv (nn_succ_succ (SequenceAverages.hS T.A) T.A.mT T.A.k 0)).surjective x
  have hL : T.A.L = 2 * SequenceAverages.hS T.A + 1 := L_eq T.A
  have hL' : ((2 * SequenceAverages.hS T.A + 1 : ℕ) : ℝ) * a0 T.shift.fine = a0 T.A := by
    rw [← hL]
    exact SeqDom.IsLocalShift.L_mul_a0_fine
  have hpow : T.A.L ≤ T.A.L ^ (T.n + 1) := Nat.le_self_pow T.n.succ_ne_zero _
  have ha := a0_pos T.shift.fine
  have hle : ((2 * SequenceAverages.hS T.A + 1 : ℕ) : ℝ) * a0 T.shift.fine ≤ T.spacing := by
    rw [hL', ← SeqDom.sp_zero]
    exact T.A.sp_mono (Nat.zero_le _)
  have hpow : T.A.L ≤ T.A.L ^ (T.n + 1) := Nat.le_self_pow T.n.succ_ne_zero _
  have h12 := T.twelve_le_L
  -- the averages at the plaquette read sites of `Y`, as are the corners of their plaquettes
  have hmem {z : Site (SequenceAverages.N0 T.shift.fine)}
      (hz : Blocks.dinf z (up (SequenceAverages.hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤
        2 * T.A.L + 2) : T.shift.fine.ef z ∈ T.Y := by
    refine hs.region_subset (hs.fine_mem_region_of_dist hx ?_)
    rw [T.shift.dist_fine_ef_ef_cast, spacing, ← T.A.sp_shift T.n]
    have h : (Blocks.dinf z (up (SequenceAverages.hS T.A) T.A.mT (T.A.k + 1) 0 y) : ℝ) ≤
        5 * (T.A.L : ℝ) ^ (T.n + 1) := by
      exact_mod_cast hz.trans (by omega)
    exact (mul_le_mul_of_nonneg_right h ha.le).trans_eq (mul_assoc _ _ _)
  have hplaq (κ κ' : Fin 4) (z : Site (SequenceAverages.N0 T.shift.fine))
      (hz : Blocks.dinf z (up (SequenceAverages.hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤
        2 * (2 * SequenceAverages.hS T.A + 1)) :
      CoreLean.hs (((plaq T.quadB.U κ κ' z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤
        T.α * (a0 T.shift.fine / T.spacing) ^ 2 := by
    have hstep {w : Site (SequenceAverages.N0 T.shift.fine)} {B : ℕ} (κ : Fin 4)
        (hw : Blocks.dinf w (up (SequenceAverages.hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤ B) :
        Blocks.dinf (w + unit _ κ) (up (SequenceAverages.hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤ B + 1 :=
      (Blocks.dinf_triangle _ w _).trans (by have := dinf_add_unit w κ; omega)
    rw [← hL] at hz
    exact T.curvature κ κ' z ⟨hmem (hz.trans (by omega)), hmem ((hstep κ hz).trans (by omega)),
      hmem ((hstep κ' hz).trans (by omega)), hmem (hstep κ' (hstep κ hz))⟩
  have h := H (m := T.A.mT) (k := T.A.k) (by have := T.one_le_n; have := T.n_le; omega) T.quadB.U
    T.gauge 0 ha hle T.α_nonneg ((le_add_of_nonneg_right T.γ_nonneg).trans hT) le_rfl y μ μ' hμ
    hplaq fun κ z _ ↦ by simpa using T.α_nonneg
  refine ⟨(h.1 μ y (RetainedUnit.plaqBond_1 μ μ' y)).2,
    (h.1 μ' y (RetainedUnit.plaqBond_4 μ μ' y)).2, ?_⟩
  rw [← hL']
  exact h.2.1

variable (hG ν) in
/-- **The bound of the functions of the cubes of the two runs** (Supplement
`prop:two-run-remainder`(iii); Core, the proof of `lem:remainder-local`): for `α + γ ≤ c`,
parameters with `|s(Δ)| ≤ e^{κ₁}` and `𝔟` with values in `𝔤ᶜ` and `‖𝔟‖_{∞,(-1)} ≤ c`, the functions
`f^B_□(s; 𝔟)` and `f^A_□(s; 𝔟)` are at most `C M⁴`. -/
theorem exists_norm_cubeAction_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsParameter Yc σ s → (∀ c, c.1.2.1 ∈ T.zB Yc σ → 𝔟 c ∈ G.lieC) → T.normData Yc σ 𝔟 ≤ c →
      ∀ {q : ℕ} (k : Fin 4 → Fin q),
        ‖T.famB.cubeAction Yc σ s T.quadB k 𝔟‖ ≤ C * ((T.A.L : ℝ) ^ T.m) ^ 4 ∧
        ‖T.famA.cubeAction Yc σ s T.quadA k (T.shift.rowMap T.E_eq 𝔟)‖ ≤
          C * ((T.A.L : ℝ) ^ T.m) ^ 4 := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_normB_fieldB_le_of_mem_lieC hG ν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_normA_fieldA_le hG ν
  obtain ⟨c₃, hc₃, H₃⟩ := exists_hs_plaq_quadA_le hG ν hGc
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  refine ⟨min (min c₁ (min c₂ c₃)) (min (1 / (8192 * (C₁ + C₂ + 1))) (1 / (1024 * Real.sqrt N))),
    by positivity, 16 * (ν.L : ℝ) ^ 12, by positivity, fun T hT Yc σ s 𝔟 hs h𝔟 hle q k ↦ ?_⟩
  obtain ⟨⟨hT₁, hT₂, hT₃⟩, hT₄, hT₅⟩ : (_ ∧ _ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨⟨hle₁, hle₂, -⟩, hle₄, -⟩ : (_ ∧ _ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hle
  have hα := T.α_nonneg
  have hγ := T.γ_nonneg
  have hd := T.normData_nonneg Yc σ 𝔟
  have hsmall {D : ℝ} (hD : 0 ≤ D) (hDle : D ≤ C₁ + C₂) :
      D * (T.normData Yc σ 𝔟 + T.γ) ≤ 1 / 4096 :=
    calc D * (T.normData Yc σ 𝔟 + T.γ)
        ≤ (C₁ + C₂ + 1) * (1 / (8192 * (C₁ + C₂ + 1)) + 1 / (8192 * (C₁ + C₂ + 1))) := by
          gcongr <;> linarith
      _ = 1 / 4096 := by field_simp; norm_num
  have hsqrt : Real.sqrt N * (2 * T.α) ≤ 1 / 512 :=
    calc Real.sqrt N * (2 * T.α) ≤ Real.sqrt N * (2 * (1 / (1024 * Real.sqrt N))) := by
          gcongr; linarith
      _ = 1 / 512 := by field_simp; norm_num
  have hmn : 1 ≤ T.m + T.n := by have := T.one_le_n; omega
  rw [← T.L_eq]
  constructor
  · refine norm_phiBox_cubeZeta_le (S := T.shift.fine) (m := T.m) (n := T.n + 1) T.famB.hM T.famB.hR
      ?_ ?_ (by omega) k (β := ν.β₀) (α := T.α) hα (by nlinarith)
      ((H₁ T hT₁ Yc σ s 𝔟 hs h𝔟 hle₁).trans (hsmall hC₁ (by linarith))) ?_
    · exact (T.shift.fine_Ω_succ T.one_le_n).trans (T.Ω_eq _ le_rfl)
    · exact (T.shift.fine_Ω_succ T.n.succ_pos).trans T.Ω_succ_eq
    · rintro x ⟨κ, z, hz, hdist⟩ μ μ' -
      rw [show sp T.shift.fine.L T.shift.fine.k (T.n + 1) = T.spacing from T.A.sp_shift T.n]
      have hx := near_mem_enlargement (space_ne_zero_mem _ hz) hdist
      exact ⟨fun Z ↦ by rw [G.opNorm_Ad (T.gauge μ x)]; linarith [norm_nonneg Z],
        fun Z ↦ by rw [G.opNorm_Ad (T.gauge μ' x)]; linarith [norm_nonneg Z],
        hs.hs_plaq_quadB_le hx μ μ'⟩
  · refine norm_phiBox_cubeZeta_le (S := T.A) (m := T.m) (n := T.n) T.famA.hM T.famA.hR
      (T.Ω_eq _ le_rfl) T.Ω_succ_eq hmn k (β := ν.β) (α := 2 * T.α) (by positivity) hsqrt
      ((H₂ T hT₂ Yc σ s 𝔟 hs h𝔟 hle₂).2.trans (hsmall hC₂ (by linarith))) ?_
    rintro x ⟨κ, z, hz, hdist⟩ μ μ' hμ
    have hx := near_mem_enlargement (space_ne_zero_mem _ hz) hdist
    obtain ⟨h₁, h₂, h₃⟩ := H₃ T hT₃ Yc σ s hs x hx μ μ' hμ
    exact ⟨fun Z ↦ by rw [G.opNorm_Ad h₁]; linarith [norm_nonneg Z],
      fun Z ↦ by rw [G.opNorm_Ad h₂]; linarith [norm_nonneg Z], h₃⟩

section Continuation

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
  {𝔟 : LBond T.shift.fine → Matrix (Fin N) (Fin N) ℂ}

/-- The data of run A have values in `𝔤ᶜ` on `Z(σ)`, if those of run B have. -/
theorem IsParameter.rowMap_mem_lieC (hs : T.IsParameter Yc σ s)
    (h𝔟 : ∀ c, c.1.2.1 ∈ T.zB Yc σ → 𝔟 c ∈ G.lieC) (c : LBond T.A) (hc : c.1.2.1 ∈ T.zA Yc σ) :
    T.shift.rowMap T.E_eq 𝔟 c ∈ G.lieC :=
  h𝔟 (T.shift.layerBond T.E_eq c) (T.zA_subset_zB hs hc)

/-- **The continuation from real to complex arguments** (Supplement `prop:two-run-remainder`(iii),
by `lem:two-constants-real`).  Let the functions of a cube of the two runs be at most `M'` for the
parameters of the step and data with values in `𝔤ᶜ` and `‖𝔟‖ ≤ r`, and let their difference be at
most `δ` at real arguments there.  Then the difference is at most `δ^{θ_c} (2M')^{1-θ_c}` for
`|s(Δ)| ≤ ¼ e^{κ₁}` and `‖𝔟‖ ≤ ¼ r/√N`. -/
theorem norm_cubeAction_sub_le_of_real {q : ℕ} (k : Fin 4 → Fin q) {r M' δ : ℝ} (hr : 0 < r)
    (hr₁₂ : Real.exp (112 * ν.κfam) * r ≤ ν.c₁₂)
    (hM : ∀ s 𝔟, T.IsParameter Yc σ s → (∀ c, c.1.2.1 ∈ T.zB Yc σ → 𝔟 c ∈ G.lieC) →
      T.normData Yc σ 𝔟 ≤ r → ‖T.famB.cubeAction Yc σ s T.quadB k 𝔟‖ ≤ M' ∧
        ‖T.famA.cubeAction Yc σ s T.quadA k (T.shift.rowMap T.E_eq 𝔟)‖ ≤ M')
    (hδ : ∀ s 𝔟, T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ r →
      ‖T.famB.cubeAction Yc σ s T.quadB k 𝔟 -
        T.famA.cubeAction Yc σ s T.quadA k (T.shift.rowMap T.E_eq 𝔟)‖ ≤ δ)
    (hs : T.IsParameter Yc σ s) (hs₄ : ∀ i ∈ σ, ‖s i‖ ≤ Real.exp ν.κ / 4)
    (h𝔟 : ∀ c, c.1.2.1 ∈ T.zB Yc σ → 𝔟 c ∈ G.lieC)
    (hle : T.normData Yc σ 𝔟 ≤ r / Real.sqrt N / 4) :
    ‖T.famB.cubeAction Yc σ s T.quadB k 𝔟 -
      T.famA.cubeAction Yc σ s T.quadA k (T.shift.rowMap T.E_eq 𝔟)‖ ≤
      δ ^ Complex.twoConstantsExponent * (2 * M') ^ (1 - Complex.twoConstantsExponent) := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  have hκ := Real.exp_pos ν.κ
  let W := (σ → ℂ) × (retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat)
  let χ : W →L[ℂ] (LBond T.shift.fine → Mat) :=
    (scaledData (T.zB Yc σ) hG).comp (ContinuousLinearMap.snd ℂ _ _)
  let ρA : (LBond T.shift.fine → Mat) →L[ℂ] (LBond T.A → Mat) :=
    ContinuousLinearMap.pi fun c ↦ ContinuousLinearMap.proj (T.shift.layerBond T.E_eq c)
  let τ : W →L[ℂ] (σ → ℂ) := ContinuousLinearMap.fst ℂ _ _
  -- the arguments of the step for the points of the product of the two balls
  have hpar {z : W} (hz : ‖z.1‖ ≤ Real.exp ν.κ) : T.IsParameter Yc σ (extendParam σ (τ z)) :=
    ⟨hs.centre, hs.cells, fun c hc ↦ by
      rw [extendParam_of_mem _ hc]; exact (norm_le_pi_norm z.1 _).trans hz, hs.region_subset⟩
  have hlie (z : W) (c) (hc : c.1.2.1 ∈ T.zB Yc σ) : χ z c ∈ G.lieC := scaledData_mem_lieC hc
  have hdata {z : W} (hz : ‖z.2‖ ≤ r / Real.sqrt N) : T.normData Yc σ (χ z) ≤ r :=
    layerNorm_scaledData_le.trans ((mul_le_mul_of_nonneg_left hz hN.le).trans_eq (by field_simp))
  have hball {z : W} (hz : z ∈ Metric.ball (0 : σ → ℂ) (Real.exp ν.κ) ×ˢ
      Metric.ball (0 : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat)
        (r / Real.sqrt N)) : ‖z.1‖ ≤ Real.exp ν.κ ∧ ‖z.2‖ ≤ r / Real.sqrt N :=
    ⟨(mem_ball_zero_iff.1 hz.1).le, (mem_ball_zero_iff.1 hz.2).le⟩
  have hE := (Real.exp_pos (112 * ν.κfam)).le
  have hsmallB {z : W} (hz : ‖z.2‖ ≤ r / Real.sqrt N) : T.famB.IsSmallData Yc σ 1 (χ z) :=
    ⟨hlie z, by
      rw [one_mul, T.numB.c₁₂_eq]
      exact (mul_le_mul_of_nonneg_left (hdata hz) hE).trans hr₁₂⟩
  have hsmallA {z : W} (hz : ‖z.1‖ ≤ Real.exp ν.κ ∧ ‖z.2‖ ≤ r / Real.sqrt N) :
      T.famA.IsSmallData Yc σ 1 ((ρA.comp χ) z) :=
    ⟨(hpar hz.1).rowMap_mem_lieC (hlie z), by
      rw [one_mul, T.numA.c₁₂_eq]
      exact (mul_le_mul_of_nonneg_left
        (((hpar hz.1).layerNorm_rowMap_le (χ z)).trans (hdata hz.2)) hE).trans hr₁₂⟩
  -- the argument `(s, 𝔟)` as a point of the product
  obtain ⟨u, hu, hu𝔟⟩ := exists_scaledData_eq (S := T.shift.fine) hG h𝔟
  have key := norm_sub_le_rpow_mul_rpow_of_prod_ball (F := ℂ) hκ (div_pos hr hN)
    (f := fun z : W ↦ T.famB.cubeAction Yc σ (extendParam σ (τ z)) T.quadB k (χ z))
    (g := fun z : W ↦ T.famA.cubeAction Yc σ (extendParam σ (τ z)) T.quadA k ((ρA.comp χ) z))
    (M := M') (m := δ)
    (fun z hz ↦ ((hpar (hball hz).1).isDefinedAtB.analyticAt_cubeAction
      (hsmallB (hball hz).2) k).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ ((hpar (hball hz).1).isDefinedAtA.analyticAt_cubeAction
      (hsmallA (hball hz)) k).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ hM _ _ (hpar (hball hz).1) (hlie z) (hdata (hball hz).2))
    (fun z hz hsa ↦ by
      have h₁ := (mem_closedBall_zero_iff.1 hz.1).trans (half_le_self hκ.le)
      have h₂ := (mem_closedBall_zero_iff.1 hz.2).trans (half_le_self (div_pos hr hN).le)
      refine hδ _ _ ⟨hpar h₁, fun c hc ↦ ?_, fun c hc ↦ ?_⟩ (hdata h₂)
      · refine (congrArg Complex.im (extendParam_of_mem (τ z) hc)).trans ?_
        exact Complex.conj_eq_iff_im.1 (congrFun (congrArg Prod.fst hsa) ⟨c, hc⟩)
      · exact scaledData_mem_lie (congrArg Prod.snd hsa) hc)
    (z := (fun c ↦ s c, u))
    ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦
      hs₄ c c.prop), mem_closedBall_zero_iff.2 (hu.trans hle)⟩
  have hB : T.famB.cubeAction Yc σ s T.quadB k (scaledData (T.zB Yc σ) hG u) =
      T.famB.cubeAction Yc σ s T.quadB k 𝔟 := by
    rw [ParameterFamilies.cubeAction, ParameterFamilies.cubeAction,
      ParameterFamilies.solution_eq_of_eqOn_zSigma hu𝔟]
  have hA : T.famA.cubeAction Yc σ s T.quadA k
      (T.shift.rowMap T.E_eq (scaledData (T.zB Yc σ) hG u)) =
      T.famA.cubeAction Yc σ s T.quadA k (T.shift.rowMap T.E_eq 𝔟) := by
    rw [ParameterFamilies.cubeAction, ParameterFamilies.cubeAction,
      ParameterFamilies.solution_eq_of_eqOn_zSigma
        (𝔟 := T.shift.rowMap T.E_eq (scaledData (T.zB Yc σ) hG u))
        (𝔟' := T.shift.rowMap T.E_eq 𝔟) fun c hc ↦ hu𝔟 _ (T.zA_subset_zB hs hc)]
  rw [← hB, ← hA, ← T.famB.cubeAction_extendParam s, ← T.famA.cubeAction_extendParam s]
  exact key

end Continuation

end TwoRunStep

end CoreLean.WilsonLoop
