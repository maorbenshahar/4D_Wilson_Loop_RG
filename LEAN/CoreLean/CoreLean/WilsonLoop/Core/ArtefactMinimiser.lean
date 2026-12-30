module

public import CoreLean.WilsonLoop.Core.ArtefactVariation
public import CoreLean.WilsonLoop.Core.AverageCurvature
public import CoreLean.WilsonLoop.Core.L1Dist
public import CoreLean.WilsonLoop.Core.MinimiserNearPoint
public import CoreLean.WilsonLoop.Core.SmoothGaugeCurvature

/-!
# The blocking artefact at the minimiser of the finer lattice

The parts `K_X = F(M(X)) - 𝓛₂ᵀF(X)` and `q_X = -𝒫ᵀF(X)` of the first variation of the blocking
artefact (`Core/ArtefactVariation.lean`) are small in the units of the layers, if `X` is a regular
configuration of run B: `a_j²‖K_X(p')‖ ≤ C (a₀/a_j)^β` and `a_j³‖q_X(c)‖ ≤ C a₀/a_j`, where `j` is
the layer of `p'` and of `c` (Supplement, `Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`,
`lem:artefact-minimiser`).  The first bound is the Hölder continuity of the first differences near
a point: `F(M(X))` and `𝓛₂ᵀF(X)` are means of the transported values of `F(X)` near `p'`, up to the
second order in the plaquettes.  The second is the quadratic bound of `q_X`.

## Main statements

* `CoreLean.WilsonLoop.exists_norm_artefactCurv_le`: the bound of `K_X` by the plaquettes and the
  oscillation of the transported curvature, on one pair of lattices.
* `CoreLean.WilsonLoop.norm_artefactSource_le_of_plaqBoundHS`: the bound of `q_X` by the plaquettes
  near the bond.
* `CoreLean.WilsonLoop.exists_artefact_bounds_of_mem_regularFields`: `eq:artefact-minimiser` for
  every configuration of `𝔘(α)` of run B.
* `CoreLean.WilsonLoop.exists_artefact_bounds_of_isMinimal`: **`lem:artefact-minimiser`**.

## Implementation notes

* The source reduces the gauge transforms `X = (U^B)^w` to `w = 1` by the covariance of `K_X` and
  `q_X`.  Here the bounds hold for every configuration of `𝔘(α)`, which is invariant under gauge
  transformations, so this step is not needed.
* The constants are those of `Core/MinimiserNearPoint.lean`: `ε₁` appears as `R₂M₁B₃ε₁`, under the
  condition `R₂M₁B₃ε₁ ≤ c`, for the source's `L²B₃ε₁ ≤ c_𝓛` and `2¹⁴√N R₂M₁B₃ε₁ ≤ 1`.

## References

* Supplement, `lem:artefact-minimiser`, `eq:artefact-minimiser`, `lem:average-curvature`,
  `lem:average-lift`, `lem:minimiser-near-point`; Core, `lem:current-plaquettes`.
-/

@[expose] public section

open Finset Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open AverageHolo BlockHolonomies BlockPaths Blocks LatticeKappa LatticePaths RegularAverages

/-- The curvature vanishes at a degenerate plaquette. -/
theorem curv_self [NeZero n] (a : ℂ) (hG : G.LieInput) (U : Config N n) (μ : Fin 4) (x : Site n) :
    curv a hG U μ μ x = 0 := by
  ext i j
  have h := congrFun₂ (congrFun (curv_antisymm a hG U μ μ) x) i j
  rw [Matrix.neg_apply] at h
  rw [Matrix.zero_apply]
  linear_combination h / 2

/-- **The curvature is bounded by the plaquette** (Core, the proof of `lem:current-plaquettes`):
`‖F(U)(p)‖ ≤ √N |a|⁻² |U(∂p) - 1|` for a gauge field. -/
theorem norm_curv_le_hs [NeZero n] [NeZero N] (a : ℂ) (hG : G.LieInput) {U : Config N n}
    (hU : U.IsGaugeField) (μ ν : Fin 4) (x : Site n) :
    ‖curv a hG U μ ν x‖ ≤ ‖a‖⁻¹ ^ 2 * (Real.sqrt N * hs (((plaq U μ ν x : GLN) : Mat) - 1)) := by
  rw [curv, norm_smul, norm_inv, norm_pow, ← inv_pow]
  refine mul_le_mul_of_nonneg_left ((opNorm_le_sqrt_mul_hs _).trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left ((hs_proj_le hG _).trans (hs_imW_le (hol_isU hU _)))
    (Real.sqrt_nonneg _)

namespace WilsonLoop

/-! ### The two parts on one pair of lattices -/

section Local

variable [NeZero n] {L : ℕ} [NeZero (L * n)] {X : Config N (L * n)} {y : Site n}

omit [NeZero n] [NeZero (L * n)] in
theorem two_le_of_two_mul_add_two_le (hn : 2 * L + 2 ≤ L * n) : 2 ≤ n := by
  by_contra! h
  have := Nat.mul_le_mul_left L (show n ≤ 1 by omega)
  omega

omit [NeZero n] in
/-- The coordinates of a site near the centre of a block, for a site of the box `Δ(p')`. -/
theorem rep_le_of_mem_boxR (hn : 2 * L + 2 ≤ L * n) (hL : Odd L) {μ ν : Fin 4} {z : Site (L * n)}
    (hz : z ∈ boxR (scaleSite L y) (loD (L / 2)) (hiD (L / 2) μ ν)) (σ : Fin 4) :
    AxialReference.rep (scaleSite L y) (L / 2) z σ ≤ 3 * (L / 2 : ℕ) + 1 := by
  have hh := Nat.two_mul_div_two_add_one_of_odd hL
  obtain ⟨m, hm, rfl⟩ := hz
  have hm' (σ : Fin 4) : -((L / 2 : ℕ) : ℤ) ≤ m σ ∧ m σ ≤ 3 * (L / 2 : ℕ) + 1 := by
    have h₁ := hm σ
    simp only [loD, hiD] at h₁
    split_ifs at h₁ <;> omega
  rw [AxialReference.rep_ofs _ _ fun σ ↦ ⟨(hm' σ).1, (hm' σ).2.trans (by omega)⟩]
  exact (hm' σ).2

omit [NeZero n] in
/-- **The mean curvature is a mean** (Supplement, the proof of `lem:artefact-minimiser`): its
distance from a matrix `Z` is at most that of the transported values of `F(X)` at the plaquettes of
the box `Δ(p')`. -/
theorem norm_meanCurv_sub_le (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) (a : ℂ) (hG : G.LieInput)
    {μ ν : Fin 4} (hμν : μ ≠ ν) {Z : Mat} {ω : ℝ} (hω : 0 ≤ ω)
    (h : ∀ z, (∀ σ, AxialReference.rep (scaleSite L y) (L / 2) z σ ≤ 3 * (L / 2 : ℕ) + 1) →
      ‖Ad (uG X (scaleSite L y) (L / 2) z) (curv (a / L) hG X μ ν z) - Z‖ ≤ ω) :
    ‖meanCurv a hG L X μ ν y - Z‖ ≤ ω := by
  have hh := Nat.two_mul_div_two_add_one_of_odd hL
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by have := hL.pos; positivity
  have hL1 : (L : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 hL.pos.ne')
  set T : Pts (L / 2) → ℕ → ℕ → Mat := fun x i j ↦
    Ad (uG X (scaleSite L y) (L / 2)
        (ofs (scaleSite L y) (offP (L / 2) x) + i • unit _ μ + j • unit _ ν))
      (curv (a / L) hG X μ ν
        (ofs (scaleSite L y) (offP (L / 2) x) + i • unit _ μ + j • unit _ ν)) with hT
  have hcard : (Fintype.card (Pts (L / 2)) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  have e : meanCurv a hG L X μ ν y - Z = ((L : ℂ) ^ 2)⁻¹ • ((Fintype.card (Pts (L / 2)) : ℂ)⁻¹ •
      ∑ x, ∑ i ∈ range L, ∑ j ∈ range L, (T x i j - Z)) := by
    simp only [sum_sub_distrib, sum_const, card_range, card_univ, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℂ (Fintype.card _), inv_smul_smul₀ hcard, smul_smul L L Z,
      ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_mul, ← sq, inv_smul_smul₀ hL1]
    rfl
  rw [e, norm_smul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ hL0]
  refine norm_card_inv_smul_sum_le hω fun x i hi j hj ↦ h _ fun σ ↦ ?_
  exact rep_le_of_mem_boxR hn hL
    (plaqIn_translate hμν (offP_inM _ x) (i := i) (j := j) (by omega) (by omega)).1 σ

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ}

/-- **The bound of `K_X`** (Supplement, the proof of `lem:artefact-minimiser`, "The bound of
`K_X`"), on one pair of lattices: if the plaquettes of `X` near the centre of the block of `y` are
at most `α`, and the values of `F(X)` there, transported along the axial paths, lie within `ω` of
one matrix, then `‖K_X(p_{μν}(y))‖ ≤ C L⁴ a⁻² α² + 2ω`, with a constant `C` which depends on `G` and the
radius of the average only. -/
theorem exists_norm_artefactCurv_le (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} [NeZero n] {L : ℕ} [NeZero (L * n)], Odd L → 2 * L + 2 ≤ L * n →
      ∀ {a : ℝ}, 0 < a → ∀ (X : GField G (L * n)) (y : Site n) (μ ν : Fin 4) {α ω : ℝ}, 0 ≤ α →
      PlaqBoundHS X.toConfig {z | dinf z (scaleSite L y) ≤ 5 * L} α → 0 ≤ ω →
      ∀ {Z : Mat}, (∀ z,
        (∀ σ, AxialReference.rep (scaleSite L y) (L / 2) z σ ≤ 3 * (L / 2 : ℕ) + 1) →
        ‖Ad (uG X.toConfig (scaleSite L y) (L / 2) z) (curv ((a : ℂ) / L) hG X.toConfig μ ν z) -
          Z‖ ≤ ω) →
      ‖artefactCurv a hG L X.toConfig (blockAverage G hr L X).toConfig μ ν y‖ ≤
        C * (L : ℝ) ^ 4 * α ^ 2 / a ^ 2 + 2 * ω := by
  obtain ⟨C, hC, H⟩ := exists_norm_curv_blockAverage_sub_meanCurv_le hr hG
  refine ⟨C, hC, ?_⟩
  intro n _ L _ hL hn a ha X y μ ν α ω hα hP hω Z hZ
  have : NeZero L := ⟨hL.pos.ne'⟩
  rcases eq_or_ne μ ν with rfl | hμν
  · have e : artefactCurv a hG L X.toConfig (blockAverage G hr L X).toConfig μ μ y = 0 := by
      simp only [artefactCurv, Pi.sub_apply, axialLift₂Transpose_apply, curv_self]
      simp [CoreLean.Ad]
    rw [e, norm_zero]
    positivity
  have hLpos := hL.pos
  have hball {z} (hz : z ∈ boxR (scaleSite L y) (loD (L / 2)) (hiD (L / 2) μ ν)) :
      dinf z (scaleSite L y) ≤ 5 * L := by
    refine dinf_le_iff.2 fun σ ↦ ?_
    rw [← AxialReference.rep_cast (scaleSite L y) (L / 2) z σ]
    refine (cd_intCast_le _).trans ?_
    have := (AxialReference.rep_range (scaleSite L y) (L / 2) z σ).1
    have := rep_le_of_mem_boxR hn hL hz σ
    omega
  have h₁ := H hL hn X a y μ ν hα fun μ' ν' z hz ↦
    hP μ' ν' z ⟨hball hz.1, hball hz.2.1, hball hz.2.2.1, hball hz.2.2.2⟩
  rw [Complex.norm_real, Real.norm_of_nonneg ha.le, ← le_div_iff₀' (by positivity)] at h₁
  have h₂ := norm_meanCurv_sub_le (X := X.toConfig) (y := y) hL hn a hG hμν hω hZ
  have h2n := two_le_of_two_mul_add_two_le hn
  have h₃ := norm_axialLift₂Transpose_sub_le (X := X.toConfig)
    (F := curv ((a : ℂ) / L) hG X.toConfig) hL h2n hμν (y := y) (Z := Z) (ω := ω)
    fun x hx _ _ ↦ hZ x fun σ ↦ by
      have := (bm_blockSite hL h2n x σ).2
      rw [hx] at this
      omega
  rw [artefactCurv, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
  set P := curv (a : ℂ) hG (blockAverage G hr L X).toConfig μ ν y
  set Q := meanCurv (a : ℂ) hG L X.toConfig μ ν y
  set T := axialLift₂Transpose L X.toConfig (curv ((a : ℂ) / L) hG X.toConfig) μ ν y
  have e : P - T = (P - Q) + (Q - Z) - (T - Z) := by abel
  rw [e]
  linarith [norm_sub_le ((P - Q) + (Q - Z)) (T - Z), norm_add_le (P - Q) (Q - Z)]

/-- **The bound of `q_X` by the plaquettes near a bond** (Supplement, the proof of
`lem:artefact-minimiser`, "The bound of `q_X`"): `‖q_X(c)‖ ≤ 6 · 2¹⁶ N² L⁵ a⁻³ α²`, if the
plaquettes of `X` near `c` are at most `α`, `L² α ≤ c_𝓛`. -/
theorem norm_artefactSource_le_of_plaqBoundHS (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) {a : ℝ} (ha : 0 < a) (X : GField G (L * n)) {α : ℝ}
    (hα : 0 ≤ α) (hs : (L : ℝ) ^ 2 * α ≤ averageLiftConst N r) (ρ : Fin 4) (y : Site n)
    (hP : PlaqBoundHS X.toConfig {z | dinf z (scaleSite L y) ≤ 5 * L} α) :
    ‖artefactSource ha hG L X.toConfig (blockAverage G hr L X).toConfig ρ y‖ ≤
      6 * 2 ^ 16 * N ^ 2 * (L : ℝ) ^ 5 * α ^ 2 / a ^ 3 := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hh := Nat.two_mul_div_two_add_one_of_odd hL
  have h2n := two_le_of_two_mul_add_two_le hn
  -- a plaquette which crosses the bond has its first corner near the block
  have hcross {μ ν : Fin 4} {x : Site (L * n)} {ρ' : Fin 4} {y' : Site n}
      (h : IsCrossedBy L μ ν x ρ' y') :
      dinf x (scaleSite L y') ≤ L / 2 + 1 := by
    obtain ⟨z, hz, rfl, -⟩ := h
    have h₁ : dinf x z ≤ 1 := by
      rcases hz with ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩
      · simp
      · rw [dinf_comm]; exact dinf_add_unit _ _
      · simp
      · rw [dinf_comm]; exact dinf_add_unit _ _
    have h₂ : dinf z (scaleSite L (blockSite L n z)) ≤ L / 2 := by
      refine dinf_le_iff.2 fun σ ↦ ?_
      rw [← AxialReference.rep_cast (scaleSite L (blockSite L n z)) (L / 2) z σ]
      refine (cd_intCast_le _).trans ?_
      have := bm_blockSite hL h2n z σ
      omega
    have := dinf_triangle x z (scaleSite L (blockSite L n z))
    omega
  have hb : ‖(a : ℂ) / L‖ = a / L := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, Complex.norm_natCast]
  refine (norm_artefactSource_le hr hG hL hn ha X (φ := (a / L)⁻¹ ^ 2 * (Real.sqrt N * α)) hα
    (by positivity) hs (fun μ ν x hx ρ' y' hx' μ' ν' z hz ↦ hP μ' ν' z ?_)
    (fun μ ν x hx ↦ ?_)).trans_eq ?_
  · have hd {w} (hw : blockPair L ρ' y' w) : dinf w (scaleSite L y) ≤ 5 * L := by
      have h₁ := dinf_scaleSite_le_of_blockPair hw
      have h₂ := hcross hx'
      have h₃ := hcross hx
      have h₄ := dinf_triangle w (scaleSite L y') (scaleSite L y)
      have h₅ := dinf_triangle (scaleSite L y') x (scaleSite L y)
      rw [dinf_comm (scaleSite L y') x] at h₅
      omega
    exact ⟨hd hz.1, hd hz.2.1, hd hz.2.2.1, hd hz.2.2.2⟩
  · have h₁ := norm_curv_le_hs ((a : ℂ) / L) hG X.isGaugeField_toConfig μ ν x
    rw [hb] at h₁
    refine h₁.trans ?_
    have h₂ := hcross hx
    have hstep (w : Site (L * n)) (σ) : dinf (w + unit _ σ) (scaleSite L y) ≤
        dinf w (scaleSite L y) + 1 := by
      have := dinf_triangle (w + unit _ σ) w (scaleSite L y)
      have := dinf_add_unit w σ
      omega
    have h₃ := hstep x μ
    have h₄ := hstep x ν
    have h₅ := hstep (x + unit _ μ) ν
    have hp := hP μ ν x ⟨by simp only [Set.mem_ofPred_eq]; omega,
      by simp only [Set.mem_ofPred_eq]; omega, by simp only [Set.mem_ofPred_eq]; omega,
      by simp only [Set.mem_ofPred_eq]; omega⟩
    gcongr
  · have hN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
    field_simp
    linear_combination (N : ℝ) * α ^ 2 * hN

end Local

/-! ### The two parts in the units of the layers -/

section Layers

variable {S S' : Scales}

/-- A frame in the unit `a_n` is a smooth form, with the constant of one Hölder exponent for the
form and its first differences, and the oscillation of another exponent on a set of the diameter
`d`. -/
theorem IsBoxFrame.isSmoothForm {m : ℕ} {β β' t t' : ℝ} {Λ : Finset (Site S.size)}
    {U : Config N S.size} {v : Site S.size → GLN} {A : Form1 N S.size}
    (h : IsBoxFrame S G m β t Λ U v A) (h' : IsBoxFrame S G m β' t' Λ U v A) (hβ : 0 ≤ β)
    (ht : 0 ≤ t) {d : ℕ} (hd : ∀ x ∈ Λ, ∀ z ∈ Λ, d1 x z ≤ d) :
    IsSmoothForm G (S.spacing 0) (S.spacing m) Λ (U.gauge v) A t'
      (2 * t * ((d : ℝ) / S.L ^ m) ^ β) where
  form_mem := h.form_mem
  eq_expU := h.gauge_eq
  norm_le := h'.norm_le
  norm_gradU_le _ hx := h'.norm_gradU_le hx
  norm_gradU_sub_le x z hx hz := by
    refine (h.norm_gradU_sub_le hβ hx hz).trans ?_
    have := hd x (mem_bondsIn.1 (hx 0).1).1 z (mem_bondsIn.1 (hz 0).1).1
    gcongr

/-- **The plaquettes of a regular configuration near a site of the layer `i + 1`** are at most
`α (a₀/a_i)²` (Supplement, the proof of `lem:artefact-minimiser`, "The plaquettes"). -/
theorem plaqBoundHS_of_mem_regularFields {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
    {hG : G.LieInput} {α : ℝ} (hα : 0 ≤ α) {X : GField G S.size}
    (hX : SupportField.restrict univ X ∈ regularFields D univ hG α) {i ρ : ℕ} {x : Site S.size}
    (hx : x ∈ D.Ω (i + 1)) (hi : i < S.k) (hρ : ρ ≤ R * S.L ^ e * S.L ^ i) :
    PlaqBoundHS X.toConfig {z | dinf z x ≤ ρ} (α * (S.spacing 0 / S.spacing i) ^ 2) := by
  intro μ ν z hz
  have hsub := D.siteBox_subset_Ω_pred hx hi hρ
  refine plaqDev_le_of_forall_mem_plaquettesIn (D := univ ∩ D.Ω i) (V := X) (by positivity)
    (((restrict_mem_regularFields_iff X).1 hX).1 i hi.le) (plaqCorners_subset_iff.2 ?_)
  simp only [univ_inter]
  exact ⟨hsub (mem_siteBox.2 hz.1), hsub (mem_siteBox.2 hz.2.1), hsub (mem_siteBox.2 hz.2.2.1),
    hsub (mem_siteBox.2 hz.2.2.2)⟩

variable [NeZero N]

/-- **The transported curvature near a block, read on a lattice of an equal size** (Supplement, the
proof of `lem:artefact-minimiser`): `IsSmoothForm.norm_Ad_uG_curv_sub_le` at the centre of the block
of `y`, for a field `X` on a lattice of a size `m = L n`. -/
theorem IsSmoothForm.exists_norm_Ad_uG_curv_cast_sub_le [NeZero n] {L m : ℕ} [NeZero m]
    [NeZero (L * n)] (e : m = L * n) (hL : Odd L) (hG : G.LieInput) {X : GField G m} {b s t w : ℝ}
    {Λ : Finset (Site m)} {u : Site m → GLN} {A : Form1 N m} (hu : ∀ x ∈ Λ, u x ∈ G.carrier)
    (H : IsSmoothForm G b s Λ (X.toConfig.gauge u) A t w) (hb : 0 < b) (hbs : L * b ≤ s)
    (ht : t ≤ 1 / 48) {y : Site n}
    (hΛ : ∀ x, dinf x ((scaleSite L y).cast e.symm) ≤ 3 * (L / 2) + 1 → IsInnerSite Λ x)
    (μ ν : Fin 4) :
    ∃ Z : Mat, ∀ z,
      (∀ σ, AxialReference.rep (scaleSite L y) (L / 2) z σ ≤ 3 * (L / 2 : ℕ) + 1) →
      s ^ 2 * ‖Ad (uG (X.cast e).toConfig (scaleSite L y) (L / 2) z)
          (curv (b : ℂ) hG (X.cast e).toConfig μ ν z) - Z‖ ≤
        2 * w + 2 ^ 10 * Real.sqrt N * t ^ 2 * (L * b / s) := by
  subst e
  have hh := Nat.two_mul_div_two_add_one_of_odd hL
  refine ⟨Ad (u (scaleSite L y))⁻¹ (curv (b : ℂ) hG (X.toConfig.gauge u) μ ν (scaleSite L y)),
    fun z hz ↦ ?_⟩
  have h := H.norm_Ad_uG_curv_sub_le hG X.isGField_toConfig hu hb (h := L / 2) (by rwa [hh]) ht hΛ
    hz μ ν
  rwa [hh] at h

/-- The units of the two runs: `a_{-1}/a_{j-1} = a_0/a_j`. -/
theorem Scales.IsShift.spacing_zero_div (h : S.IsShift S') (j : ℕ) :
    S'.spacing 0 / S'.spacing j = S.spacing 0 / S.spacing j := by
  have h₁ := (S.spacing_pos 0).ne'
  have h₂ := (S'.spacing_pos 0).ne'
  have h₃ : (S.L : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast S.L_pos.ne')
  rw [S.spacing_eq_pow_mul j, S'.spacing_eq_pow_mul j, h.L_eq]
  field_simp

omit [NeZero N] in
/-- The centre of the block of a site `y` of the layer `j` lies in the layer `j + 1` of run B. -/
theorem DomainSeq.IsShift.sc_cast_scaleSite {h : S.IsShift S'} {e e' : ℕ} {he : e ≤ S.mT}
    {he' : e' ≤ S'.mT} {R R' : ℕ} {D : DomainSeq S e he R} {D' : DomainSeq S' e' he' R'}
    (hD : D.IsShift h D') (y : Site S.size) :
    D'.toDomSeq.sc ((scaleSite S.L y).cast h.size_eq.symm) = D.toDomSeq.sc y + 1 := by
  have key {m : ℕ} (e : m = S.L * S.size) :
      blockSite S.L S.size ((scaleSite S.L y).cast e.symm) = y := by
    subst e
    exact blockSite_scaleSite S.odd_L y
  rw [hD.sc_eq, key h.size_eq]

omit [NeZero N] in
/-- **The plaquettes of a regular configuration of run B near the block of a site** `y` of the layer
`j` are at most `α (a₀/a_j)²` (Supplement, the proof of `lem:artefact-minimiser`). -/
theorem plaqBoundHS_cast_of_mem_regularFields {h : S.IsShift S'} {e : ℕ} {he : e ≤ S.mT}
    {he' : e ≤ S'.mT} {R : ℕ} {D : DomainSeq S e he R} {D' : DomainSeq S' e he' R}
    (hD : D.IsShift h D') {hG : G.LieInput} {α : ℝ} (hα : 0 ≤ α) {X : GField G S'.size}
    (hX : SupportField.restrict univ X ∈ regularFields D' univ hG α) (hR : 5 * S.L ≤ R * S.L ^ e)
    (y : Site S.size) :
    PlaqBoundHS (X.cast h.size_eq).toConfig {z | dinf z (scaleSite S.L y) ≤ 5 * S.L}
      (α * (S.spacing 0 / S.spacing (D.toDomSeq.sc y)) ^ 2) := by
  have hy := (mem_sdiff.1 (D'.mem_sdiff_sc ((scaleSite S.L y).cast h.size_eq.symm))).1
  rw [hD.sc_cast_scaleSite] at hy
  have hk : D.toDomSeq.sc y < S'.k := by
    rw [h.k_eq]
    exact Nat.lt_succ_of_le (D.toDomSeq.sc_le y)
  have := plaqBoundHS_of_mem_regularFields hα hX hy hk (ρ := 5 * S.L) (by
    rw [h.L_eq]
    exact hR.trans (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _)))
  rw [h.spacing_zero_div] at this
  rw [plaqBoundHS_cast_iff]
  convert this using 1
  ext z
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← dinf_cast h.size_eq z,
    Site.cast_symm_cast]

/-- **The oscillation of the transported curvature near a block of run B** (Supplement, the proof of
`lem:artefact-minimiser`), from a frame of run B on the sites within `3L` of the centre of the
block, in the unit `a_j` of run A. -/
theorem IsBoxFrame.exists_norm_Ad_uG_curv_cast_sub_le (h : S.IsShift S') (hG : G.LieInput) {j : ℕ}
    {β β' t t' : ℝ} {X : GField G S'.size} {y : Site S.size} {v : Site S'.size → GLN}
    {A : Form1 N S'.size}
    (H : IsBoxFrame S' G (j + 1) β t (siteBox ((scaleSite S.L y).cast h.size_eq.symm) (3 * S.L))
      X.toConfig v A)
    (H' : IsBoxFrame S' G (j + 1) β' t' (siteBox ((scaleSite S.L y).cast h.size_eq.symm) (3 * S.L))
      X.toConfig v A)
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (ht : 0 ≤ t) (ht' : t' ≤ 1 / 48) (μ ν : Fin 4) :
    ∃ Z : Mat, ∀ z,
      (∀ σ, AxialReference.rep (scaleSite S.L y) (S.L / 2) z σ ≤ 3 * (S.L / 2 : ℕ) + 1) →
      S.spacing j ^ 2 * ‖Ad (uG (X.cast h.size_eq).toConfig (scaleSite S.L y) (S.L / 2) z)
          (curv ((S.spacing 0 : ℂ) / S.L) hG (X.cast h.size_eq).toConfig μ ν z) - Z‖ ≤
        (96 * t + 2 ^ 10 * Real.sqrt N * t' ^ 2) * (S.spacing 0 / S.spacing j) ^ β := by
  have hL₃ := S.three_le_L
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hs := S.spacing_pos j
  have ha := S.spacing_pos 0
  set y' : Site S'.size := (scaleSite S.L y).cast h.size_eq.symm with hy'
  have hsm := H.isSmoothForm H' hβ ht (d := 24 * S.L) fun x hx z hz ↦ by
    have h₁ := d1_le_four_dinf x z
    have h₂ := dinf_triangle x y' z
    have h₃ := mem_siteBox.1 hx
    have h₄ := mem_siteBox.1 hz
    rw [dinf_comm z y'] at h₄
    omega
  have eb : (S.L : ℝ) * S'.spacing 0 = S.spacing 0 := by
    rw [h.spacing_zero]
    field_simp
  have hle : S.spacing 0 ≤ S.spacing j := S.spacing_monotone (Nat.zero_le j)
  rw [h.spacing_succ] at hsm
  obtain ⟨Z, hZ⟩ := hsm.exists_norm_Ad_uG_curv_cast_sub_le h.size_eq S.odd_L hG H.gauge_mem
    (S'.spacing_pos 0) (by rwa [eb]) ht' (y := y) (fun x hx ↦
      isInnerSite_of_forall_dinf_le (x := y') (r := 3 * (S.L / 2) + 1)
        (fun z hz ↦ mem_siteBox.2 (by rw [dinf_comm]; omega)) (by rwa [dinf_comm])) μ ν
  refine ⟨Z, fun z hz ↦ ?_⟩
  have h₁ := hZ z hz
  rw [eb, h.spacing_zero, Complex.ofReal_div, Complex.ofReal_natCast] at h₁
  refine h₁.trans ?_
  have hσ₀ : 0 < S.spacing 0 / S.spacing j := by positivity
  have hσ₁ : S.spacing 0 / S.spacing j ≤ 1 := (div_le_one hs).2 hle
  have hσβ : S.spacing 0 / S.spacing j ≤ (S.spacing 0 / S.spacing j) ^ β := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hσ₀ hσ₁ hβ₁
  have e₁ : ((24 * S.L : ℕ) : ℝ) / S'.L ^ (j + 1) = 24 * (S.spacing 0 / S.spacing j) := by
    rw [h.L_eq, S.spacing_eq_pow_mul j, pow_succ]
    push_cast
    field_simp
  have h₂ : (((24 * S.L : ℕ) : ℝ) / S'.L ^ (j + 1)) ^ β ≤
      24 * (S.spacing 0 / S.spacing j) ^ β := by
    rw [e₁, Real.mul_rpow (by norm_num) hσ₀.le]
    gcongr
    simpa using Real.rpow_le_rpow_of_exponent_le (x := 24) (by norm_num) hβ₁
  have h₃ := mul_le_mul_of_nonneg_left h₂ ht
  have h₄ := mul_le_mul_of_nonneg_left hσβ
    (by positivity : 0 ≤ 2 ^ 10 * Real.sqrt N * t' ^ 2)
  linarith

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ}

/-- **The blocking artefact at a regular configuration of run B** (Supplement,
`lem:artefact-minimiser`, for every configuration of `𝔘(α)`; see the implementation notes).  There
are `m₀`, `c > 0` and `C(β) ≥ 0`, which depend on `G`, `L` and the radius of the average only, with
the following property.  Let `D`, `D'` be the sequences of the two runs, with a block size
`L^e ≥ L M`, `M ≥ L^{m₀}`, a separation of at least `27` and `10 L^e < L^{m_𝕋}`.  Then every
`X ∈ 𝔘(α)` of run B with `M α ≤ c` satisfies the hypothesis of `lem:average-lift`(ii), and for a
site `y` of the layer `j` of run A, at the plaquettes with the first corner `y` and the bonds from
`y`, `a_j²‖K_X(p')‖ ≤ C(β) M α (a₀/a_j)^β` for `0 < β < 1` and
`a_j³‖q_X(c)‖ ≤ 6 · 2¹⁶ N² L⁵ α² a₀/a_j`. -/
theorem exists_artefact_bounds_of_mem_regularFields (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 5 ≤ L) :
    ∃ (m₀ : ℕ) (c : ℝ) (C : ℝ → ℝ), 0 < c ∧ (∀ β, 0 ≤ C β) ∧
      ∀ {S S' : Scales}, S.L = L → ∀ (h : S.IsShift S') {e : ℕ} {he : e ≤ S.mT} {he' : e ≤ S'.mT}
        {R : ℕ} {D : DomainSeq S e he R} {D' : DomainSeq S' e he' R}, D.IsShift h D' →
      ∀ {M : ℕ}, L ^ m₀ ≤ M → L * M ≤ L ^ e → 27 ≤ R → 10 * L ^ e < L ^ S.mT →
      ∀ {α : ℝ}, 0 ≤ α → M * α ≤ c → ∀ {X : GField G S'.size},
        SupportField.restrict univ X ∈ regularFields D' univ hG α →
      (S.L : ℝ) ^ 2 * α ≤ averageLiftConst N r ∧
      (∀ μ y, PlaqBoundHS (X.cast h.size_eq).toConfig {z | blockPair S.L μ y z} α) ∧
      ∀ y : Site S.size,
        (∀ β : ℝ, 0 < β → β < 1 → ∀ μ ν : Fin 4, S.spacing (D.toDomSeq.sc y) ^ 2 *
          ‖artefactCurv (S.spacing 0 : ℂ) hG S.L (X.cast h.size_eq).toConfig
            (h.average hr X).toConfig μ ν y‖ ≤
            C β * (M * α) * (S.spacing 0 / S.spacing (D.toDomSeq.sc y)) ^ β) ∧
        ∀ ρ : Fin 4, S.spacing (D.toDomSeq.sc y) ^ 3 *
          ‖artefactSource (S.spacing_pos 0) hG S.L (X.cast h.size_eq).toConfig
            (h.average hr X).toConfig ρ y‖ ≤
            6 * 2 ^ 16 * N ^ 2 * (L : ℝ) ^ 5 * α ^ 2 *
              (S.spacing 0 / S.spacing (D.toDomSeq.sc y)) := by
  obtain ⟨m₀, c, B, hc, hB, Hnear⟩ := exists_boxFrame_near_of_mem_regularFields (G := G) hG hL
  obtain ⟨C, hC, HK⟩ := exists_norm_artefactCurv_le (G := G) hr hG
  have hLr : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hcL := averageLiftConst_pos (N := N) hr.pos
  have hB₂ := hB (1 / 2)
  refine ⟨max m₀ 1, min (min c 1) (min (1 / (48 * (B (1 / 2) + 1))) (averageLiftConst N r / L ^ 2)),
    fun β ↦ C * L ^ 4 + 192 * B β + 2 ^ 11 * Real.sqrt N * B (1 / 2), by positivity,
    fun β ↦ by have := hB β; positivity, ?_⟩
  intro S S' hSL h e he he' R D D' hD M hM hMe hR hmT α hα hαc X hX
  subst hSL
  obtain ⟨⟨hc₁, hc₂⟩, hc₃, hc₄⟩ := by simpa only [le_min_iff] using hαc
  have hLM : S.L ≤ M := (Nat.le_self_pow (by omega) S.L).trans hM
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hM₀ : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hαM : α ≤ M * α := le_mul_of_one_le_left hα hM₁
  have hs : (S.L : ℝ) ^ 2 * α ≤ averageLiftConst N r := by
    rw [le_div_iff₀ (by positivity)] at hc₄
    nlinarith [mul_le_mul_of_nonneg_left hαM (sq_nonneg (S.L : ℝ))]
  have hn : 2 * S.L + 2 ≤ S.L * S.size := by
    have := S.four_mul_pow_lt_size (Nat.zero_le _)
    rw [pow_zero] at this
    have := Nat.mul_le_mul_left S.L (show 5 ≤ S.size by omega)
    omega
  have hO := S.odd_L
  -- the plaquettes near the centre of the block of a site of the layer `i`
  have hR₅ : 5 * S.L ≤ R * S.L ^ e :=
    Nat.mul_le_mul (by omega) ((Nat.le_mul_of_pos_right _ (by omega)).trans hMe)
  have hplaq := plaqBoundHS_cast_of_mem_regularFields hD hα hX hR₅
  have hσ₁ (y : Site S.size) : S.spacing 0 / S.spacing (D.toDomSeq.sc y) ≤ 1 :=
    (div_le_one (S.spacing_pos _)).2 (S.spacing_monotone (Nat.zero_le _))
  refine ⟨hs, fun μ y μ' ν' z hz ↦ ?_, fun y ↦ ?_⟩
  · have hd {w} (hw : blockPair S.L μ y w) : dinf w (scaleSite S.L y) ≤ 5 * S.L :=
      (dinf_scaleSite_le_of_blockPair hw).trans (by omega)
    refine (hplaq y μ' ν' z ⟨hd hz.1, hd hz.2.1, hd hz.2.2.1, hd hz.2.2.2⟩).trans
      (mul_le_of_le_one_right hα (pow_le_one₀ ?_ (hσ₁ y)))
    exact (div_pos (S.spacing_pos _) (S.spacing_pos _)).le
  have ha := S.spacing_pos 0
  have hs₀ := S.spacing_pos (D.toDomSeq.sc y)
  have hσ₁ := hσ₁ y
  obtain ⟨v, A, hA⟩ := Hnear h.L_eq D'
    ((Nat.pow_le_pow_right S.L_pos (le_max_left _ _)).trans hM) hMe hR (h.mT_eq ▸ hmT)
    (subset_univ _) hα hc₁ hX
    ((scaleSite S.L y).cast h.size_eq.symm) (subset_univ _)
  rw [SupportField.extend_restrict_univ, hD.sc_cast_scaleSite] at hA
  replace hA (β : ℝ) (hβ : 0 < β) (hβ₁ : β < 1) := (hA β hβ hβ₁).mono (siteBox_mono _
    (show 3 * S.L ≤ M * S.L ^ (D.toDomSeq.sc y + 1) from (mul_comm _ _).trans_le (Nat.mul_le_mul hLM
      ((by omega : 3 ≤ S.L).trans (Nat.le_self_pow (Nat.succ_ne_zero _) S.L)))))
  have hplaq := hplaq y
  set a := S.spacing 0
  set s := S.spacing (D.toDomSeq.sc y)
  set σ := a / s with hσ
  have hσ₀ : 0 < σ := by positivity
  rw [Scales.IsShift.average_def]
  refine ⟨fun β hβ hβ₁ μ ν ↦ ?_, fun ρ ↦ ?_⟩
  · have hσβ : σ ≤ σ ^ β := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hσ₀ hσ₁ hβ₁.le
    -- the oscillation of the transported curvature
    have ht₁ : B (1 / 2) * (M * α) ≤ 1 / 48 := by
      rw [le_div_iff₀ (by positivity)] at hc₃
      nlinarith [mul_nonneg hM₀ hα]
    obtain ⟨Z, hZ⟩ := (hA β hβ hβ₁).exists_norm_Ad_uG_curv_cast_sub_le h hG
      (hA (1 / 2) (by norm_num) (by norm_num)) hβ.le hβ₁.le
      (mul_nonneg (hB β) (mul_nonneg hM₀ hα)) ht₁ μ ν
    replace hZ (z) (hz : ∀ σ, AxialReference.rep (scaleSite S.L y) (S.L / 2) z σ ≤
        3 * (S.L / 2 : ℕ) + 1) :
        ‖Ad (uG (X.cast h.size_eq).toConfig (scaleSite S.L y) (S.L / 2) z)
            (curv ((a : ℂ) / S.L) hG (X.cast h.size_eq).toConfig μ ν z) - Z‖ ≤
          (96 * B β + 2 ^ 10 * Real.sqrt N * B (1 / 2)) * (M * α) * σ ^ β / s ^ 2 := by
      rw [le_div_iff₀' (by positivity)]
      refine (hZ z hz).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have h₀ : 0 ≤ B (1 / 2) * (M * α) := mul_nonneg hB₂ (mul_nonneg hM₀ hα)
      have h₁ : (B (1 / 2) * (M * α)) ^ 2 ≤ B (1 / 2) * (M * α) := by nlinarith
      have := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2 ^ 10 * Real.sqrt N)
      linarith
    have h₁ := HK hO hn ha (X.cast h.size_eq) y μ ν (by positivity) hplaq
      (by have := hB β; positivity) hZ
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
    have e₁ : s ^ 2 * (C * (S.L : ℝ) ^ 4 * (α * σ ^ 2) ^ 2 / a ^ 2 +
        2 * ((96 * B β + 2 ^ 10 * Real.sqrt N * B (1 / 2)) * (M * α) * σ ^ β / s ^ 2)) =
        C * (S.L : ℝ) ^ 4 * (α ^ 2 * σ ^ 2) +
          (192 * B β + 2 ^ 11 * Real.sqrt N * B (1 / 2)) * (M * α) * σ ^ β := by
      rw [hσ]
      field_simp
      ring
    have h₂ : α ^ 2 * σ ^ 2 ≤ (M * α) * σ ^ β := by
      have : α ^ 2 ≤ M * α := by nlinarith
      have : σ ^ 2 ≤ σ ^ β := by nlinarith
      gcongr
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ C * (S.L : ℝ) ^ 4)
    rw [e₁]
    linarith
  · have h₁ := norm_artefactSource_le_of_plaqBoundHS hr hG hO hn ha (X.cast h.size_eq)
      (α := α * σ ^ 2) (by positivity)
      ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hα (pow_le_one₀ hσ₀.le hσ₁))
        (by positivity)).trans hs) ρ y hplaq
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq ?_
    rw [hσ]
    field_simp

/-- **The blocking artefact at the minimisers of run B** (Supplement, `lem:artefact-minimiser`; see
the implementation notes for the constants).  There are `m₀`, `c > 0` and `C(β) ≥ 0`, which depend
on `G`, `L` and the radius of the average only, such that under (H1) and (H2), with `m₀ ≤ eM₁` for
`M₁ = L^{eM₁}` and `R₂M₁B₃ε₁ ≤ c`, every gauge transform `X = (U^B)^w` of a minimal configuration of
run B satisfies the hypothesis of `lem:average-lift`(ii) and the bounds `eq:artefact-minimiser`: for
a site `y` of the layer `j` of run A, `a_j²‖K_X(p')‖ ≤ C(β) R₂M₁B₃ε₁ (a₀/a_j)^β` at the plaquettes
with the first corner `y`, for `0 < β < 1`, and `a_j³‖q_X(c)‖ ≤ 6 · 2¹⁶ N² L⁵ (B₃ε₁)² a₀/a_j` at the
bonds from `y`. -/
theorem exists_artefact_bounds_of_isMinimal (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 5 ≤ L) :
    ∃ (m₀ : ℕ) (c : ℝ) (C : ℝ → ℝ), 0 < c ∧ (∀ β, 0 ≤ C β) ∧
      ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG → m₀ ≤ K.eM₁ →
      ∀ {S S' : Scales} {h : S.IsShift S'} {e : ℕ} {he : e ≤ S.mT} {he' : e ≤ S'.mT}
        {R : ℕ} {D : DomainSeq S e he R} {D' : DomainSeq S' e he' R}, D.IsShift h D' →
      ∀ {V : Data G S} {ε₁ : ℝ}, K.EqualData hr D V ε₁ → (K.R₂ * K.M₁ : ℕ) * (K.B₃ * ε₁) ≤ c →
      ∀ (X₀ : GField G (S'.cellNum 0)) {U : SupportField G univ},
        IsMinimal hr D' univ hG K.a₀v (V.shift h X₀) U →
      ∀ (w : Site S'.size → G.carrier) {X : GField G S'.size}, X = (U.extend 1).gauge w →
      (S.L : ℝ) ^ 2 * (K.B₃ * ε₁) ≤ averageLiftConst N r ∧
      (∀ μ y, PlaqBoundHS (X.cast h.size_eq).toConfig {z | blockPair S.L μ y z} (K.B₃ * ε₁)) ∧
      ∀ y : Site S.size,
        (∀ β : ℝ, 0 < β → β < 1 → ∀ μ ν : Fin 4, S.spacing (D.toDomSeq.sc y) ^ 2 *
          ‖artefactCurv (S.spacing 0 : ℂ) hG S.L (X.cast h.size_eq).toConfig
            (h.average hr X).toConfig μ ν y‖ ≤
            C β * ((K.R₂ * K.M₁ : ℕ) * (K.B₃ * ε₁)) *
              (S.spacing 0 / S.spacing (D.toDomSeq.sc y)) ^ β) ∧
        ∀ ρ : Fin 4, S.spacing (D.toDomSeq.sc y) ^ 3 *
          ‖artefactSource (S.spacing_pos 0) hG S.L (X.cast h.size_eq).toConfig
            (h.average hr X).toConfig ρ y‖ ≤
            6 * 2 ^ 16 * N ^ 2 * (L : ℝ) ^ 5 * (K.B₃ * ε₁) ^ 2 *
              (S.spacing 0 / S.spacing (D.toDomSeq.sc y)) := by
  obtain ⟨m₀, c, C, hc, hC, H⟩ := exists_artefact_bounds_of_mem_regularFields (G := G) hr hG hL
  refine ⟨m₀, c, C, hc, hC, ?_⟩
  intro K hK hm S S' h e he he' R D D' hD V ε₁ E hεc X₀ U hU w X hX
  have := E.neZero_R
  have hM : L ^ m₀ ≤ K.R₂ * K.M₁ :=
    (Nat.pow_le_pow_right K.L_pos hm).trans (Nat.le_mul_of_pos_left _ K.R₂_pos)
  have hreg := gauge_mem_regularFields ((E.minimalOrbit_shift hK h).mem_regularFields_of_isMinimal
    E.nonneg E.le_a₁v ((hD.isRegularData_shift_univ_iff hr X₀ V).2 E.isRegularData) hU) w
  have e : SupportField.restrict univ X = U.gauge w := by
    rw [hX, ← SupportField.restrict_extend (GField.gauge 1 w) (U.gauge w),
      SupportField.extend_gauge]
  exact H E.L_eq h hD hM E.L_mul_le E.le_R E.ten_mul_lt (mul_nonneg K.B₃_pos.le E.nonneg) hεc
    (by rwa [e])

end Layers

end WilsonLoop

end CoreLean
