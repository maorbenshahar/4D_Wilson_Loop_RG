module

public import CoreLean.WilsonLoop.Core.ParameterFieldLocality
public import CoreLean.ParamLocR
public import CoreLean.ParamMonoE

/-!
# Restricting the sources of the chain to a component

## Main statements

* `ReadsCurrent.force_of_splitBy` restricts the Green operator to the part of the
  parameter set that splits the walks.
* `ReadsCurrent.isSmallSource_of_splitBy` restricts the full smallness test.

## Implementation notes

The Green operator is linear. For the complementary current each summand has
zero projection, so its sum does too, without a separate summability assumption.

## References

Core `prop:parameter-field`(iv), (vii), `def:chain-fields`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies PartitionUnity
  RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
  {ΩD : Set (Tor (ellT T.L T.mT))}
  {E : ParameterFamilies T hG m n κ ΩD} {σ σ' : Finset (Tor (ellT T.L T.mT))}
  {s s' : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}
  {𝔧 : Form1 N (SequenceAverages.N0 T)} {𝔟 : LBond T → Matrix (Fin N) (Fin N) ℂ}

local notation "Y" => YSigma (S := T) m n ∅ σ
local notation "Y₀" => YSigma (S := T) m n ∅ σ'
local notation "C₀" => region T m n ∅ σ'
local notation "splitWalks" => SplitBy (hD := E.hD) (RW := E.RW) Y Y₀

/-- Pointwise support at the first cube, as in the walk construction of `G̃`. -/
def FirstCubeSupport {ΩD : Set (Tor (ellT T.L T.mT))}
    (E : ParameterFamilies T hG m n κ ΩD) : Prop :=
  ∀ i Φ f μ x, x ∉ enl (E.ωT i).first.1 0 → E.KT i Φ f μ x = 0

private theorem ReadsCurrent.force_p (hE : E.ReadsCurrent) (h : E.IsDefinedAt ∅ σ s Φ)
    (j : Form1 N (SequenceAverages.N0 T)) :
    (E.force ∅ σ s Φ j).val = opParam m n ∅ E.ωT E.KT (extendParam σ fun c ↦ s c)
      Φ (0, 0, j) :=
  hE.force_eq h fun μ x _ ↦ by rw [fSource_zero_zero]

private theorem force_support (h : E.IsDefinedAt ∅ σ s Φ)
    (hs : splitWalks) (hv : E.FirstCubeSupport) (hE : E.ReadsCurrent)
    (hj : formP C₀ 𝔧 = 0) : formP C₀ (E.force ∅ σ s Φ 𝔧).val = 0 := by
  rw [hE.force_p h, ← formPL_apply]
  unfold opParam
  by_cases hsum : Summable fun i ↦ walkParam m n ∅ (extendParam σ fun c ↦ s c) (E.ωT i) •
      E.KT i Φ (0, 0, 𝔧)
  · rw [(formPL C₀).map_tsum hsum]
    refine (tsum_congr (g := fun _ ↦ 0) ?_).trans tsum_zero
    intro i
    by_cases hi : walkParam m n ∅ (extendParam σ fun c ↦ s c) (E.ωT i) = 0
    · rw [hi, zero_smul, map_zero]
    have hX := h.walk_subset i hi
    rw [map_smul, formPL_apply, opTerm_formP E.famT hv C₀ (divP C₀)
      (fun X f hX ↦ divP_rest_in E.β _ X hX f)
      (fun X f hX ↦ divP_rest_out E.β _ X hX f) i Φ (h.adm.mono hX)
      (walk_side hs _ hX), divP_zero_zero, hj]
    exact (congrArg (_ • ·) (map_zero (E.KT i Φ))).trans (smul_zero _)
  · rw [tsum_eq_zero_of_not_summable hsum, map_zero]

private theorem on_cells (h : E.IsDefinedAt ∅ σ s Φ) (hσ : σ' ⊆ σ)
    (he : ∀ c ∈ σ', s c = s' c) (c) (hc : c ∈ paramCubes (S := T) m n ∅)
    (hC : ∃ x, T.ef x ∈ C₀ ∧ T.ef x ∈ cell (piSide (S := T) m n) c) :
    extendParam σ (fun d ↦ s d) c = extendParam σ' (fun d ↦ s' d) c := by
  obtain ⟨y, (hy | hy), hyc⟩ := hC
  · exact hy.elim
  obtain ⟨d, hd, hyd⟩ := Set.mem_iUnion₂.1 hy
  obtain rfl := cell_unique E.le_top hc.1 (h.cells (hσ hd)).1 hyc hyd
  simp [extendParam, hσ hd, Finset.mem_coe.1 hd, he _ hd]

/-- Core `prop:parameter-field`(iv), (vii), restriction of the operator applied
to any current on a component. The parameters off the component are free. -/
theorem ReadsCurrent.force_of_splitBy (hE : E.ReadsCurrent) (hv : E.FirstCubeSupport)
    (h : E.IsDefinedAt ∅ σ s Φ) (hσ : σ' ⊆ σ) (hs : splitWalks)
    (𝔧 : Form1 N (SequenceAverages.N0 T)) :
    formP C₀ (E.force ∅ σ s Φ 𝔧).val = (E.force ∅ σ' s Φ 𝔧).val := by
  have h' := h.mono hσ
  have he : (E.force ∅ σ s Φ (formP C₀ 𝔧)).val = (E.force ∅ σ' s Φ 𝔧).val := by
    rw [hE.force_p h, hE.force_p h', ← divP_zero_zero]
    refine (opParam_congr_C E.famT C₀ (divP C₀) (fun X f hX ↦ divP_rest_out E.β _ X hX f)
      E.le_top hs (on_cells h hσ (s' := s) fun _ _ ↦ rfl)
      ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩
      (fun i hi ↦ ⟨h.walk_subset i hi, h.adm.mono (h.walk_subset i hi)⟩)
      (fun i hi ↦ ⟨(h'.walk_subset i hi).trans (YSigma_mono (Finset.coe_subset.2 hσ)),
        h'.adm.mono (h'.walk_subset i hi)⟩) _).trans ?_
    unfold opParam
    congr 1
    funext i
    by_cases hi : walkParam m n ∅ (extendParam σ' fun c ↦ s c) (E.ωT i) = 0
    · simp [hi]
    have hX := h'.walk_subset i hi
    have hr := E.famT.reads_last i Φ (h'.adm.mono hX)
    have hl : enl (E.ωT i).last.1 ((E.ωT i).last.2 + 4) ⊆ Y₀ :=
      ((enl_mono _ (by omega)).trans (enl_sub_X (E.ωT i) (c := (E.ωT i).last)
        (List.getLast_mem (E.ωT i).ne))).trans hX
    rw [hr (divP C₀ _), hr (0, 0, 𝔧), divP_rest_in E.β C₀ _ hl]
  have hz := force_support (𝔧 := 𝔧 - formP C₀ 𝔧) h hs hv hE (by
    funext μ x
    by_cases hx : T.ef x ∈ C₀ <;> simp [formP, hx])
  rw [force, map_sub, map_sub, Submodule.coe_sub, ← formPL_apply, map_sub] at hz
  refine (sub_eq_zero.mp hz).trans ?_
  change formP C₀ (E.force ∅ σ s Φ (formP C₀ 𝔧)).val = _
  rw [he]
  funext μ x
  unfold formP
  split
  · rfl
  · next hx => exact (apply_eq_zero_of_notMem_region _ hx μ).symm

private theorem force_norm_le (hE : E.ReadsCurrent) (hv : E.FirstCubeSupport)
    (hL : 12 ≤ T.L) (h : E.IsDefinedAt ∅ σ s Φ) (hσ : σ' ⊆ σ) (hs : splitWalks)
    (𝔧 : Form1 N (SequenceAverages.N0 T)) :
    landauFieldNorm Φ.U (fun _ ↦ 1) (E.force ∅ σ' s Φ 𝔧).val ≤
      landauFieldNorm Φ.U (fun _ ↦ 1) (E.force ∅ σ s Φ 𝔧).val := by
  have h12 : 12 * (T.L : ℝ) ^ 2 ≤ ((T.L ^ T.mM : ℕ) : ℝ) := by
    exact_mod_cast calc
      12 * T.L ^ 2 ≤ T.L * T.L ^ 2 := Nat.mul_le_mul_right _ hL
      _ = T.L ^ 3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hE.three_le
  have hgeo := locGeom_of_split (C := C₀) hs E.hR h12
  have hgl := landauFieldNorm_glue_le C₀ Φ.U Φ.U (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    hgeo.bond (fun _ _ _ _ ↦ rfl) (E.force ∅ σ s Φ 𝔧) 0
  have hz : formQ C₀ (0 : Form1 N (SequenceAverages.N0 T)) = 0 := by
    funext μ x
    simp [formQ]
  rw [Submodule.coe_zero, hz, add_zero, landauFieldNorm_zero',
    max_eq_left (landauFieldNorm_nonneg _ _ (fun _ ↦ zero_le_one) _),
    hE.force_of_splitBy hv h hσ hs] at hgl
  exact hgl

/-- Core `prop:parameter-field`(vii), smallness on the part with the same constant. -/
theorem ReadsCurrent.isSmallSource_of_splitBy (hE : E.ReadsCurrent)
    (hv : E.FirstCubeSupport) (hL : 12 ≤ T.L) (h : E.IsDefinedAt ∅ σ s Φ)
    (hσ : σ' ⊆ σ) (hs : splitWalks) {a : ℝ} (ha : 0 ≤ a)
    (hb : E.IsSmallSource ∅ σ s Φ a 𝔧 𝔟) : E.IsSmallSource ∅ σ' s Φ a 𝔧 𝔟 := by
  have hZ : ZSigma E.hD m n ∅ σ' ⊆ ZSigma E.hD m n ∅ σ := ZSigma_mono (Finset.coe_subset.2 hσ)
  refine ⟨fun c hc ↦ hb.mem c (hZ hc), le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (layerNorm_rowRes_le hZ (rowsOf _ 𝔟)) ?_) (by positivity)) hb.le⟩
  exact force_norm_le hE hv hL h hσ hs 𝔧

local notation "Z" => ZSigma E.hD m n ∅ σ
local notation "Z₀" => ZSigma E.hD m n ∅ σ'
local notation "op" => ParameterFamilies.operators E ∅ σ s Φ
local notation "op₀" => ParameterFamilies.operators E ∅ σ' s Φ

/-- The fixed-point and row-operator estimates used in the construction of
Core `prop:parameter-field`. These are the inputs of `solCan_mono` before
specialising the force to the current of the quadruple. -/
structure SourceEstimates {ΩD : Set (Tor (ellT T.L T.mT))}
    (E : ParameterFamilies T hG m n κ ΩD) where
  /-- The norm and radius constants at the fixed point. -/
  B : ℝ
  /-- Bound on the quadratic term. -/
  γ : ℝ
  /-- Linearisation constant. -/
  c₄ : ℝ
  /-- First radius parameter. -/
  k : ℝ
  /-- Second radius parameter. -/
  k' : ℝ
  /-- Constant of the retained triple set. -/
  C₇ : ℝ
  /-- Identification of the linearisation radius. -/
  radius : E.a₃ = retainedLinearisingRadius T.L c₄ k k' B
  /-- The ball has positive radius. -/
  pos : 0 < E.a₅
  /-- The fixed-point ball lies in the domain of linearisation. -/
  small : 4 * E.a₅ ≤ E.a₃
  /-- Fixed points at every admissible argument, as in `pf_fixedPoints_at`. -/
  fixed : ∀ ⦃σ s Φ⦄, E.IsDefinedAt ∅ σ s Φ →
    RetainedTripleSetFixedPointsAt hG (ZSigma E.hD m n ∅ σ) (0 : ℂ)
      (fun _ ↦ Φ.U) (fun _ ↦ (Φ.K, Φ.ψ, Φ.p)) (fun _ ↦ E.operators ∅ σ s Φ)
      E.β B E.θ γ c₄ k k' E.a₅ C₇
  /-- Restriction of the two row operators at zero parameters, as in `mono_ops`. -/
  rows : ∀ ⦃σ σ' s Φ⦄, E.IsDefinedAt ∅ σ s Φ → ∀ hσ : σ' ⊆ σ,
    (∀ c ∈ σ, c ∉ σ' → s c = 0) → ∀ b,
    ((E.operators ∅ σ s Φ).H b).val =
      ((E.operators ∅ σ' s Φ).H (rowRes (ZSigma_mono (Finset.coe_subset.2 hσ)) b)).val ∧
    ((E.operators ∅ σ s Φ).H₀ b).val =
      ((E.operators ∅ σ' s Φ).H₀ (rowRes (ZSigma_mono (Finset.coe_subset.2 hσ)) b)).val
  /-- The two inputs to the fixed-point map lie in its balls. -/
  balls : ∀ ⦃σ s Φ j b⦄, E.IsDefinedAt ∅ σ s Φ → E.IsSmallSource ∅ σ s Φ 1 j b →
    landauFieldNorm Φ.U (fun _ ↦ 1) ((E.operators ∅ σ s Φ).H₀ (rowsOf _ b)).val ≤ E.a₅ ∧
    landauFieldNorm Φ.U (fun _ ↦ 1) (E.force ∅ σ s Φ j).val ≤ E.a₅ / 4

/-- Core `prop:parameter-field`(vii), dropping zero parameters for any current.
In particular the current need not be that of the quadruple. -/
theorem ReadsCurrent.sourceSolution_restrict (hE : E.ReadsCurrent) (D : E.SourceEstimates)
    (h : E.IsDefinedAt ∅ σ s Φ) (hσ : σ' ⊆ σ) (hs : ∀ c ∈ σ, c ∉ σ' → s c = 0)
    (hb : E.IsSmallSource ∅ σ s Φ 1 𝔧 𝔟) :
    (E.sourceSolution ∅ σ s Φ 𝔧 𝔟).val = (E.sourceSolution ∅ σ' s Φ 𝔧 𝔟).val := by
  have hz : Z₀ ⊆ Z := ZSigma_mono (Finset.coe_subset.2 hσ)
  have ht : extendParam σ (fun c ↦ s c) = extendParam σ' (fun c ↦ s c) :=
    extendParam_restrict hσ _ fun c ↦ hs _ c.prop
  have h' := h.mono hσ
  have hgr (g : retainedTripleFineSpace hG Z) :
      ((op).green g).val = ((op₀).green (retainedTripleCompress hG Z₀ g.val)).val := by
    change _ = (E.force ∅ σ' s Φ g.val).val
    rw [h.green_apply, hE.force_p h', ht]
  have hf : (E.force ∅ σ s Φ 𝔧).val = (E.force ∅ σ' s Φ 𝔧).val := by
    rw [hE.force_p h, hE.force_p h', ht]
  have hr := D.rows h hσ hs
  obtain ⟨_, -, hp⟩ := D.fixed h
  obtain ⟨_, -, hp'⟩ := D.fixed h'
  obtain ⟨h₁, h₂⟩ := D.balls h hb
  unfold sourceSolution paramFieldSrc
  rw [D.radius]
  exact solCan_mono hz (fun b ↦ (hr b).1) (fun b ↦ (hr b).2) hgr hp hp' rfl rfl D.pos
    (D.radius ▸ D.small) (rowsOf _ 𝔟) hf h₁ h₂

/-- Core `prop:parameter-field`(iv), (vii) for the family used for the label.
Only the two row operators need restriction data. The Green operator reads
the unrestricted input by `ReadsCurrent`. -/
theorem ReadsCurrent.hasLocalSources (hE : E.ReadsCurrent) (hv : E.FirstCubeSupport)
    (hL : 12 ≤ T.L) (D : E.SourceEstimates) : E.HasLocalSources where
  isSmallSource _ _ _ _ h hσ hs _ ha _ _ hb :=
    hE.isSmallSource_of_splitBy hv hL h hσ hs ha hb
  apply_eq := by
    classical
    intro σ σ' s Φ h hσ hs j b hb x hx μ
    set s₀ := σ'.piecewise s 0 with hs₀
    have hz (c) (_ : c ∈ σ) (hc : c ∉ σ') : s₀ c = 0 :=
      Finset.piecewise_eq_of_notMem _ _ _ hc
    have he (c) (hc : c ∈ σ') : s₀ c = s c := Finset.piecewise_eq_of_mem _ _ _ hc
    have h₀ : E.IsDefinedAt ∅ σ s₀ Φ := by
      refine ⟨h.cells, fun c hc ↦ ?_, h.lie, h.skew, h.adm⟩
      by_cases hc' : c ∈ σ'
      · rw [he c hc']
        exact h.norm_lt c hc
      · rw [hz c hc hc', norm_zero]
        exact Real.exp_pos _
    have ht : extendParam σ (fun c ↦ s₀ c) = extendParam σ' (fun c ↦ s c) :=
      (extendParam_restrict hσ _ fun c ↦ hz _ c.prop).trans (extendParam_congr he)
    have hforce : (E.force ∅ σ s₀ Φ j).val = (E.force ∅ σ' s Φ j).val := by
      rw [hE.force_p h₀, hE.force_p (h.mono hσ), ht]
    have hp := hE.force_of_splitBy hv h hσ hs j
    have hb₀ : E.IsSmallSource ∅ σ s₀ Φ 1 j b := by
      refine ⟨hb.mem, ?_⟩
      rw [hforce]
      have hgl := force_norm_le hE hv hL h hσ hs j
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hgl) (by positivity)).trans hb.le
    have hc := E.pf ∅ σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
    rw [Quad.move_zero_eq] at hc
    have h4 := (hc h.adm fun c ↦ h.norm_lt c c.prop).2.2.2.2.2.2.1.2.2.2.1
      (region T m n ∅ σ') Φ.U (fun c ↦ s₀ c) _ h.lie h.skew
    rw [Quad.move_zero_eq] at h4
    have h5 := h4 h.adm (fun c ↦ h₀.norm_lt c c.prop) hs
      ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩
      (fun c hc hcC ↦ by rw [ht]; exact on_cells h hσ (fun _ _ ↦ rfl) c hc hcC)
      (rowsOf _ b) (rowsOf _ b) (E.force ∅ σ s Φ j) (E.force ∅ σ s₀ Φ j)
      (fun c ↦ hb.mem _ c.prop) (fun c ↦ hb₀.mem _ c.prop)
      (by simpa using hb.le) (by simpa using hb₀.le) rfl
      ((hp.trans hforce.symm).trans (by
        rw [hforce]
        funext i y
        unfold formP
        split
        · rfl
        · next hy => exact apply_eq_zero_of_notMem_region _ hy i))
    have hp' := congrFun (congrFun h5 μ) x
    simp only [formP, ite_eq_left hx] at hp'
    refine hp'.symm.trans ?_
    have hh := hE.sourceSolution_restrict D h₀ hσ hz hb₀
    refine (congrFun (congrFun hh μ) x).trans ?_
    simp only [sourceSolution, force, operators, extendParam_congr he]

end CoreLean.WilsonLoop.ParameterFamilies
