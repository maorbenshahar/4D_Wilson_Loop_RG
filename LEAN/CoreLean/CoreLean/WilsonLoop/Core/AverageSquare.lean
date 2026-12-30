module

public import CoreLean.HessianOperator
public import CoreLean.WilsonLoop.Core.ConeAveragesCongr
public import CoreLean.WilsonLoop.Core.LevelAverageComposite
public import CoreLean.RelativeAverageKernelsUniform

/-!
# The square of a one-step average

Let `Q₁ = Q(V)` be the linear part of the relative average of one step, from the lattice `T^{(j)}`
to `T^{(j+1)}`, and `Q₁ᵀ` its transpose for the pairings of the two lattices. The Supplement
(`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `lem:average-square`) shows that `Q₁ᵀQ₁` is
close to a mean: in a gauge in which `V = e^{iA}` with `‖A‖ ≤ δ` near a bond `b`,

`‖((Q₁ᵀQ₁ - 1)Y)(b)‖ ≤ sup_{b'} ‖Y(b') - Y(b)‖ + C δ sup_{b'} ‖Y(b')‖`,

the suprema over the bonds within the distance `2L` of `b`, in units of the lattice `T^{(j)}`.

## Main definitions

* `CoreLean.MultiscaleAverages.QstepT`: `Q(V)ᵀ`, with `⟨Q(V)ᵀZ, B⟩ = ⟨Z, Q(V)B⟩` for the pairings at
  every pair of spacings `a`, `La` (`pairForm1_QstepT`).
* `CoreLean.MultiscaleAverages.blockIndex`: the block of a site.

## Main statements

* `CoreLean.MultiscaleAverages.QstepT_one_apply`: at the trivial configuration,
  `(Q(1)ᵀZ)_μ(s) = L⁻¹ Σ_{t < L} Z_μ(y_t)`, with `y_t` the block of `s - t e_μ`.
* `CoreLean.MultiscaleAverages.norm_QstepT_one_Qstep_one_sub_le`: the oscillation term.
* `CoreLean.MultiscaleAverages.exists_norm_QstepT_Qstep_sub_le`: **`lem:average-square`**.

## Implementation notes

* **The proof** compares `Q(V)` with `Q(1)`, where the Supplement compares it with the straight
  average `Q_st(V)`. Upstream's Lipschitz bound (`relative_average_vii_box_uniform`, Core
  `prop:relative-average`(vii)) gives `‖(Q(V) - Q(1))B‖ ≤ C δ sup ‖B‖` at once, and `Q(1)ᵀQ(1)` is a
  mean without transports. So the differences of `A` play no role: only `‖A‖ ≤ δ` is assumed, with
  `δ = α a_{-1}/a_j` in the setting of the Supplement, and neither `V` nor `A` need be real.
* **The directions.** The oscillation is over the bonds in the direction `μ` of `b`. The second
  supremum is over the bonds in all directions, since the average of a configuration with curvature
  reads the transverse bonds of its box; the Supplement writes the direction `μ` there too.

## References

* Supplement, `lem:average-square`.
* Core, `prop:relative-average`(v), (vii), `eq:straight-average`, `eq:pairing`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix
open Finset

noncomputable section

namespace CoreLean

open RelativeAverage BlockPaths LatticePaths AxialReference ConcretePairing AverageHolo Blocks
  RegularAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Norms and traces -/

/-- A matrix is bounded by its pairings: `‖X‖ ≤ N c` if `|tr(ZX)| ≤ c ‖Z‖` for every `Z`. -/
theorem norm_le_of_forall_norm_ntr_mul_le {X : Mat} {c : ℝ}
    (h : ∀ Z : Mat, ‖ntr (Z * X)‖ ≤ c * ‖Z‖) : ‖X‖ ≤ N * c := by
  rcases (norm_nonneg X).eq_or_lt with h0 | h0
  · have h1 := (norm_nonneg _).trans (h 1)
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [← h0]
    · have : 0 < ‖(1 : Mat)‖ := by
        have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
        exact norm_pos_iff.2 one_ne_zero
      rw [← h0]
      exact mul_nonneg (Nat.cast_nonneg N) (nonneg_of_mul_nonneg_left h1 this)
  · have h1 : ‖X‖ ^ 2 ≤ N * hs2 X := by
      refine (pow_le_pow_left₀ h0.le (opNorm_le_sqrt_mul_hs X) 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), hs_sq]
    have h2 : hs2 X ≤ c * ‖X‖ := by
      have := h Xᴴ
      rw [opNorm_conjTranspose] at this
      exact (Complex.re_le_norm _).trans this
    refine le_of_mul_le_mul_right ?_ h0
    calc ‖X‖ * ‖X‖ = ‖X‖ ^ 2 := (sq _).symm
      _ ≤ N * (c * ‖X‖) := h1.trans (by gcongr)
      _ = N * c * ‖X‖ := by ring

/-- `|tr(XY)| ≤ ‖X‖ ‖Y‖`. -/
theorem norm_ntr_mul_le_opNorm (X Y : Mat) : ‖ntr (X * Y)‖ ≤ ‖X‖ * ‖Y‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Subsingleton.elim (X * Y) 0, ntr, Matrix.trace_zero, mul_zero, norm_zero]
    positivity
  · exact (norm_ntr_mul_le X Y).trans
      (mul_le_mul (hs_le_opNorm hN X) (hs_le_opNorm hN Y) (hs_nonneg Y) (norm_nonneg X))

/-- A matrix is determined by its pairings. -/
theorem eq_of_forall_ntr_mul_eq {X Y : Mat} (h : ∀ Z : Mat, ntr (Z * X) = ntr (Z * Y)) : X = Y := by
  have := norm_le_of_forall_norm_ntr_mul_le (X := X - Y) (c := 0) fun Z ↦ by
    rw [mul_sub, ntr_sub, h, sub_self, norm_zero, zero_mul]
  rwa [mul_zero, norm_le_zero_iff, sub_eq_zero] at this

/-- A form carried by one bond vanishes at the other bonds. -/
theorem single1_apply_of_ne {n : ℕ} {μ ν : Fin 4} {s z : Site n} (X : Mat)
    (h : (ν, z) ≠ (μ, s)) : single1 μ s X ν z = 0 := by
  by_cases hν : ν = μ
  · subst hν
    rw [single1, Pi.single_eq_same, Pi.single_eq_of_ne]
    rintro rfl
    exact h rfl
  · rw [single1, Pi.single_eq_of_ne hν, Pi.zero_apply]

/-- A form carried by one bond is at most its value there. -/
theorem norm_single1_apply_le {n : ℕ} (μ : Fin 4) (s : Site n) (X : Mat) (ν : Fin 4)
    (z : Site n) : ‖single1 μ s X ν z‖ ≤ ‖X‖ := by
  by_cases h : (ν, z) = (μ, s)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    simp [single1]
  · rw [single1_apply_of_ne X h, norm_zero]
    exact norm_nonneg X

/-- The pairing with a form carried by one bond is the trace at this bond. -/
theorem pairForm1_single1 {n : ℕ} [NeZero n] (a : ℂ) (μ : Fin 4) (s : Site n) (X : Mat)
    (B : Form1 N n) : pairForm1 a (single1 μ s X) B = a ^ 4 * ntr (X * B μ s) := by
  rw [pairForm1_apply', Finset.sum_eq_single μ]
  · rw [wpair_apply, Finset.sum_eq_single s]
    · simp [single1]
    · intro s' _ hs'
      simp [single1, hs', ntr]
    · simp
  · intro ν _ hν
    simp [single1, hν]
  · simp

/-- The distance of a mean to a point is at most that of its terms. -/
theorem norm_inv_smul_sum_sub_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Finset ι} {c : ℕ} (hc : 0 < c) (hs : #s = c) {f : ι → E} {v : E} {K : ℝ}
    (h : ∀ i ∈ s, ‖f i - v‖ ≤ K) : ‖(c : ℂ)⁻¹ • ∑ i ∈ s, f i - v‖ ≤ K := by
  have hc' : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have e : (c : ℂ)⁻¹ • ∑ i ∈ s, f i - v = (c : ℂ)⁻¹ • ∑ i ∈ s, (f i - v) := by
    rw [sum_sub_distrib, sum_const, hs, smul_sub, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hc']
  rw [e, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  exact (norm_sum_le_of_le _ h).trans_eq (by rw [sum_const, hs, nsmul_eq_mul])

/-! ### The perturbation of the average at one bond -/

namespace RelativeAverage

/-- Two sites of the box of a bond have the distance at most `4h + 1`. -/
theorem dinf_le_of_inBoxB {n : ℕ} [NeZero n] {y : Site n} {h : ℕ} {κ : Fin 4} {z z' : Site n}
    (hz : Bm y h z ∨ Bp y h κ z) (hz' : Bm y h z' ∨ Bp y h κ z') : dinf z z' ≤ 4 * h + 1 := by
  have key : ∀ {w : Site n}, Bm y h w ∨ Bp y h κ w →
      ∀ σ, -(h : ℤ) ≤ rep y h w σ ∧ rep y h w σ ≤ 3 * h + 1 := by
    rintro w (hw | hw) σ
    · have := hw σ
      omega
    · by_cases hσ : σ = κ
      · have := (hw σ).2 hσ
        omega
      · have := (hw σ).1 hσ
        omega
  refine Finset.sup_le fun σ _ ↦ ?_
  have e : z σ - z' σ = ((rep y h z σ - rep y h z' σ : ℤ) : ZMod n) := by
    rw [Int.cast_sub, rep_cast, rep_cast]
    ring
  rw [e]
  refine (cd_intCast_le _).trans ?_
  have h₁ := key hz σ
  have h₂ := key hz' σ
  omega

/-- **The linear part of the average near the trivial configuration** (Core,
`prop:relative-average`(vii)): if `V = e^{iA}` with `‖A‖ ≤ δ` on the box of a bond, then
`‖Q(V)B - Q(1)B‖ ≤ C δ sup ‖B‖` there, the supremum over the bonds of the box. -/
theorem exists_norm_Qlin_sub_Qlin_one_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n], 4 * h + 4 ≤ n →
      ∀ (V : Config N n) (A B : Form1 N n) (y : Site n) (κ : Fin 4) {δ M : ℝ}, 0 ≤ δ → δ ≤ c →
      0 ≤ M →
      (∀ ν z, BoxBond y h κ ν z → V ν z = expU (Complex.I • A ν z) ∧ ‖A ν z‖ ≤ δ) →
      (∀ ν z, BoxBond y h κ ν z → ‖B ν z‖ ≤ M) →
      ‖Qlin V y κ h B - Qlin oneC y κ h B‖ ≤ C * δ * M := by
  classical
  obtain ⟨c, C, hc, hC, hlip⟩ := relative_average_vii_box_uniform (N := N) h
  refine ⟨c, C, hc, hC, fun {n} _ hn V A B y κ {δ M} hδ hδc hM hV hB ↦ ?_⟩
  have hU : (oneC : Config N n).IsGaugeField := fun μ x ↦ by simp [oneC]
  have hR : ∀ {F : Form1 N n} {K : ℝ}, 0 ≤ K → (∀ ν z, BoxBond y h κ ν z → ‖F ν z‖ ≤ K) →
      ‖restrictF F (InBoxB y h κ)‖ ≤ K := fun {F K} hK hF ↦
    (pi_norm_le_iff_of_nonneg hK).2 fun ν ↦ (pi_norm_le_iff_of_nonneg hK).2 fun z ↦ by
      by_cases hz : BoxBond y h κ ν z
      · rw [restrictF_box_apply F hz]
        exact hF ν z hz
      · have h0 : restrictF F (InBoxB y h κ) ν z = 0 := ite_eq_right hz
        rwa [h0, norm_zero]
  have h₁ := hlip κ oneC hU hn y δ δ hδ hδ hδc hδc
    (fun μ' ν' z _ ↦ by simp [plaq, hol_oneC, hs, hs2, ntr, hδ]) A 0
    (fun ν z hz ↦ (hV ν z hz).2) (fun _ _ _ ↦ by simpa using hδ) B
  have hV' : Qlin V y κ h B = Qlin (moveC oneC A) y κ h B :=
    Qlin_congr (by omega) (fun ν z hz ↦ by simp [moveC, oneC, (hV ν z hz).1]) fun _ _ _ ↦ rfl
  rw [moveC_zero, ← smul_sub, norm_smul, Complex.norm_natCast, sub_zero] at h₁
  rw [hV']
  refine (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.succ_pos (2 * h))).trans
    (h₁.trans ?_)
  gcongr
  · exact hR hδ fun ν z hz ↦ (hV ν z hz).2
  · exact hR hM hB

end RelativeAverage

/-! ### The transpose of the average of one step -/

namespace MultiscaleAverages

variable (h m k j : ℕ)

/-- **`Q(V)ᵀ`**, the transpose of the linear part of the average of one step for the pairings of the
lattices `T^{(j)}` and `T^{(j+1)}`, here with the weights `1` and `L⁴`; only their ratio matters
(`pairForm1_QstepT`). -/
def QstepT (V : Config N (nn h m k j)) :
    Form1 N (nn h m k (j + 1)) →ₗ[ℂ] Form1 N (nn h m k j) :=
  transpose (pairForm1 ((1 : ℝ) : ℂ)) (pairForm1 ((2 * h + 1 : ℕ) : ℂ))
    (pairForm1_nondegenerate one_pos) (Qstep h m k j V)

variable {h m k j}

/-- `⟨A, A'⟩` at the spacing `a` is `a⁴` times the pairing at the spacing `1`. -/
theorem _root_.CoreLean.ConcretePairing.pairForm1_mul {n : ℕ} [NeZero n] (a b : ℂ)
    (A A' : Form1 N n) : pairForm1 (a * b) A A' = a ^ 4 * pairForm1 b A A' := by
  simp only [pairForm1_apply', wpair_apply, mul_sum, mul_pow, mul_assoc]

/-- **`⟨Q(V)ᵀZ, B⟩ = ⟨Z, Q(V)B⟩`** for the pairings at the spacings `a` and `La`. -/
theorem pairForm1_QstepT (V : Config N (nn h m k j)) (a : ℂ) (Z : Form1 N (nn h m k (j + 1)))
    (B : Form1 N (nn h m k j)) :
    pairForm1 a (QstepT h m k j V Z) B =
      pairForm1 (a * (2 * h + 1 : ℕ)) Z (Qstep h m k j V B) := by
  have e := transpose_spec _ (pairForm1 ((2 * h + 1 : ℕ) : ℂ)) (pairForm1_nondegenerate one_pos)
    (Qstep h m k j V) Z B
  rw [pairForm1_mul, ← e, ← QstepT, ← pairForm1_mul, Complex.ofReal_one, mul_one]

/-- The value of `Q(V)ᵀZ` at a bond, tested with a matrix. -/
theorem ntr_mul_QstepT (V : Config N (nn h m k j)) (Z : Form1 N (nn h m k (j + 1))) (X : Mat)
    (μ : Fin 4) (s : Site (nn h m k j)) :
    ntr (X * QstepT h m k j V Z μ s) = ((2 * h + 1 : ℕ) : ℂ) ^ 4 *
      ∑ κ, ∑ y, ntr (Qstep h m k j V (single1 μ s X) κ y * Z κ y) := by
  have e := pairForm1_QstepT V 1 Z (single1 μ s X)
  rw [pairForm1_symm, pairForm1_single1, one_pow, one_mul, one_mul, pairForm1_symm] at e
  rw [e, pairForm1_apply', mul_sum]
  simp only [wpair_apply, mul_sum]

/-! ### The blocks -/

/-- **The block of a site**: the site `y` of `T^{(j+1)}` with `s ∈ B(Ly)`. -/
def blockIndex (hj : j < k) (s : Site (nn h m k j)) : Site (nn h m k (j + 1)) :=
  ((Equiv.ofBijective _ (RetainedUnit.blockDec_bijective h m k j hj)).symm s).1

@[simp]
theorem blockIndex_ofs (hj : j < k) (y : Site (nn h m k (j + 1))) (x : Pts h) :
    blockIndex hj (ofs (up h m k j y) (offP h x)) = y :=
  congrArg Prod.fst ((Equiv.ofBijective _
    (RetainedUnit.blockDec_bijective h m k j hj)).symm_apply_apply (y, x))

theorem exists_eq_ofs_blockIndex (hj : j < k) (s : Site (nn h m k j)) :
    ∃ x : Pts h, s = ofs (up h m k j (blockIndex hj s)) (offP h x) :=
  ⟨_, ((Equiv.ofBijective _
    (RetainedUnit.blockDec_bijective h m k j hj)).apply_symm_apply s).symm⟩

theorem blockIndex_ofs_of_inM (hj : j < k) (y : Site (nn h m k (j + 1))) {v : Fin 4 → ℤ}
    (hv : InM h v) : blockIndex hj (ofs (up h m k j y) v) = y := by
  have e : offP h (fun σ ↦ ⟨(v σ + h).toNat, by have := hv σ; omega⟩) = v := funext fun σ ↦ by
    have := hv σ
    simp only [offP]
    omega
  rw [← e, blockIndex_ofs]

/-- The bonds of `T^{(j+1)}` whose averages can read the bonds which start at `s`. -/
def readers (hj : j < k) (s : Site (nn h m k j)) (κ : Fin 4) : Finset (Site (nn h m k (j + 1))) :=
  {blockIndex hj s, blockIndex hj s - unit _ κ}

theorem mem_readers_of_boxBond (hj : j < k) {κ ν : Fin 4} {y : Site (nn h m k (j + 1))}
    {s : Site (nn h m k j)} (hb : BoxBond (up h m k j y) h κ ν s) : y ∈ readers hj s κ := by
  rw [← StraightExtension.ofs_rep (up h m k j y) h s, readers]
  rcases hb.1 with hs | hs
  · rw [blockIndex_ofs_of_inM hj y hs]
    exact mem_insert_self _ _
  · have hv : InM h (rep (up h m k j y) h s - Pi.single κ ((2 * h + 1 : ℕ) : ℤ)) := fun σ ↦ by
      by_cases hσ : σ = κ
      · have := (hs σ).2 hσ
        subst hσ
        simp only [Pi.sub_apply, Pi.single_eq_same]
        omega
      · have := (hs σ).1 hσ
        simpa [Pi.single_eq_of_ne hσ] using this
    have e := blockIndex_ofs_of_inM hj (y + unit _ κ) hv
    rw [← SFCov.ofs_up_single h m k j hj, ofs_ofs, add_sub_cancel] at e
    rw [e, add_sub_cancel_right]
    exact mem_insert_of_mem (mem_singleton_self y)

/-- The points of the lines of a bond lie in its box. -/
theorem line_mem_box (hj : j < k) (y : Site (nn h m k (j + 1))) (μ : Fin 4) (x : Pts h) {t : ℕ}
    (ht : t < 2 * h + 1) :
    Bm (up h m k j y) h (ofs (up h m k j y) (offP h x) + t • unit _ μ) ∨
      Bp (up h m k j y) h μ (ofs (up h m k j y) (offP h x) + t • unit _ μ) := by
  have hn := four_mul_add_two_le_nn h m k j hj
  have hx := offP_inM h x
  rw [← natCast_zsmul, ← ofs_add_single]
  by_cases h' : offP h x μ + t ≤ h
  · refine Or.inl (bm_ofs hn fun σ ↦ ?_)
    have := hx σ
    by_cases hσ : σ = μ
    · subst hσ
      simp only [Pi.add_apply, Pi.single_eq_same]
      omega
    · simpa [Pi.single_eq_of_ne hσ] using this
  · refine Or.inr (bp_ofs hn fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩)
    · simpa [Pi.single_eq_of_ne hσ] using hx σ
    · have := hx σ
      subst hσ
      simp only [Pi.add_apply, Pi.single_eq_same]
      omega

/-! ### The trivial configuration -/

/-- `(Q(1)B)_μ(y)` as a mean over the lines of the block, along the direction first. -/
theorem Qstep_one_apply_sum (B : Form1 N (nn h m k j)) (μ : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    Qstep h m k j 1 B μ y = (((2 * h + 1) ^ 5 : ℕ) : ℂ)⁻¹ • ∑ p ∈ univ ×ˢ range (2 * h + 1),
      B μ (ofs (up h m k j y) (offP h p.1) + p.2 • unit _ μ) := by
  rw [Qstep_one_apply, WilsonLoop.blockLineAverage_apply, sum_product, ← Complex.coe_smul]
  push_cast
  rfl

/-- **`Q(1)ᵀ`**: `(Q(1)ᵀZ)_μ(s) = L⁻¹ Σ_{t < L} Z_μ(y_t)`, with `y_t` the block of `s - t e_μ`: a
bond lies on the lines of `L` points, one for each `t` (Supplement, the proof of
`lem:average-square`). -/
theorem QstepT_one_apply (hj : j < k) (Z : Form1 N (nn h m k (j + 1))) (μ : Fin 4)
    (s : Site (nn h m k j)) :
    QstepT h m k j 1 Z μ s = ((2 * h + 1 : ℕ) : ℂ)⁻¹ • ∑ t ∈ range (2 * h + 1),
      Z μ (blockIndex hj (s - t • unit _ μ)) := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine eq_of_forall_ntr_mul_eq fun X ↦ ?_
  have hsum (y : Site (nn h m k (j + 1))) :
      ntr (Qstep h m k j 1 (single1 μ s X) μ y * Z μ y) = (((2 * h + 1 : ℕ) : ℂ) ^ 5)⁻¹ *
        ∑ x : Pts h, ∑ t ∈ range (2 * h + 1),
          if ofs (up h m k j y) (offP h x) + t • unit _ μ = s then
            ntr (X * Z μ (blockIndex hj (ofs (up h m k j y) (offP h x)))) else 0 := by
    rw [Qstep_one_apply_sum, sum_product, smul_mul_assoc, ntr_smul, Nat.cast_pow, sum_mul, ntr_sum]
    congr 1
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_mul, ntr_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [single1, Pi.single_eq_same, Pi.single_apply, blockIndex_ofs]
    split_ifs
    · rfl
    · simp [ntr]
  rw [ntr_mul_QstepT, Finset.sum_eq_single μ]
  · simp only [hsum, ← mul_sum]
    rw [← Fintype.sum_prod_type' fun (y : Site (nn h m k (j + 1))) (x : Pts h) ↦
        ∑ t ∈ range (2 * h + 1), if ofs (up h m k j y) (offP h x) + t • unit _ μ = s then
          ntr (X * Z μ (blockIndex hj (ofs (up h m k j y) (offP h x)))) else 0,
      (RetainedUnit.blockDec_bijective h m k j hj).sum_comp fun z ↦
        ∑ t ∈ range (2 * h + 1), if z + t • unit _ μ = s then
          ntr (X * Z μ (blockIndex hj z)) else 0, sum_comm]
    simp only [← eq_sub_iff_add_eq, sum_ite_eq', mem_univ, ite_true, mul_smul_comm, ntr_smul,
      mul_sum, ntr_sum, ← mul_assoc]
    refine sum_congr rfl fun t _ ↦ ?_
    congr 1
    field_simp
  · intro κ _ hκ
    refine sum_eq_zero fun y _ ↦ ?_
    rw [Qstep_one_apply_sum]
    simp [single1, hκ, ntr]
  · simp

/-- A site lies in the box of the bond in the direction `μ` from the block of `s - t e_μ`. -/
theorem mem_box_blockIndex_sub (hj : j < k) (μ : Fin 4) (s : Site (nn h m k j)) {t : ℕ}
    (ht : t < 2 * h + 1) :
    Bm (up h m k j (blockIndex hj (s - t • unit _ μ))) h s ∨
      Bp (up h m k j (blockIndex hj (s - t • unit _ μ))) h μ s := by
  obtain ⟨x, hx⟩ := exists_eq_ofs_blockIndex hj (s - t • unit _ μ)
  have := line_mem_box hj (blockIndex hj (s - t • unit _ μ)) μ x ht
  rwa [← hx, sub_add_cancel] at this

/-- **The oscillation term** (Supplement, the proof of `lem:average-square`): `Q(1)ᵀQ(1)Y` at a bond
is a mean of the values of `Y` at the bonds of the same direction within the distance `2L`. -/
theorem norm_QstepT_one_Qstep_one_sub_le (hj : j < k) (Y : Form1 N (nn h m k j)) (μ : Fin 4)
    (s : Site (nn h m k j)) {K : ℝ}
    (hK : ∀ z, dinf z s ≤ 2 * (2 * h + 1) → ‖Y μ z - Y μ s‖ ≤ K) :
    ‖QstepT h m k j 1 (Qstep h m k j 1 Y) μ s - Y μ s‖ ≤ K := by
  rw [QstepT_one_apply hj]
  refine norm_inv_smul_sum_sub_le (Nat.succ_pos _) (card_range _) fun t ht ↦ ?_
  rw [Qstep_one_apply_sum]
  refine norm_inv_smul_sum_sub_le (by positivity)
    (by simp [Pts, pow_succ]) fun p hp ↦ hK _ ?_
  exact (dinf_le_of_inBoxB (line_mem_box hj _ μ p.1 (mem_range.1 (mem_product.1 hp).2))
    (mem_box_blockIndex_sub hj μ s (mem_range.1 ht))).trans (by omega)

/-- `Q(1)` does not increase the supremum norm. -/
theorem norm_Qstep_one_apply_le {B : Form1 N (nn h m k j)} {M : ℝ} (hB : ∀ ν z, ‖B ν z‖ ≤ M)
    (μ : Fin 4) (y : Site (nn h m k (j + 1))) : ‖Qstep h m k j 1 B μ y‖ ≤ M := by
  rw [Qstep_one_apply_sum, ← sub_zero ((_ : ℂ) • _)]
  exact norm_inv_smul_sum_sub_le (by positivity) (by simp [Pts, pow_succ])
    fun p _ ↦ by rw [sub_zero]; exact hB _ _

/-! ### The perturbation of the transpose -/

/-- The average at a bond does not see a form which vanishes on the box of the bond. -/
theorem Qstep_apply_eq_zero (hj : j < k) (V : Config N (nn h m k j)) {B : Form1 N (nn h m k j)}
    {κ : Fin 4} {y : Site (nn h m k (j + 1))}
    (hB : ∀ ν z, BoxBond (up h m k j y) h κ ν z → B ν z = 0) : Qstep h m k j V B κ y = 0 := by
  rw [Qstep_apply, Qlin_congr (four_mul_add_two_le_nn h m k j hj) (V' := V) (B' := 0)
    (fun _ _ _ ↦ rfl) hB, map_zero]

/-- **The transpose of a small operator is small** (the duality of the proof of the Supplement,
`lem:average-square`): if `Q(V) - Q(1)` is at most `ε` at the bonds `c` whose boxes contain the bond
`(s, μ)`, and `‖Z(c)‖ ≤ M` there, then `Q(V)ᵀZ - Q(1)ᵀZ` is at most `8 N L⁴ ε M` at `(s, μ)`. -/
theorem norm_QstepT_sub_QstepT_one_le (hj : j < k) {V : Config N (nn h m k j)} {μ : Fin 4}
    {s : Site (nn h m k j)} {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hV : ∀ κ y, BoxBond (up h m k j y) h κ μ s → ∀ X : Mat,
      ‖Qstep h m k j V (single1 μ s X) κ y - Qstep h m k j 1 (single1 μ s X) κ y‖ ≤ ε * ‖X‖)
    {Z : Form1 N (nn h m k (j + 1))}
    (hZ : ∀ κ y, BoxBond (up h m k j y) h κ μ s → ‖Z κ y‖ ≤ M) :
    ‖QstepT h m k j V Z μ s - QstepT h m k j 1 Z μ s‖ ≤
      N * ((2 * h + 1 : ℕ) ^ 4 * (8 * (ε * M))) := by
  classical
  refine norm_le_of_forall_norm_ntr_mul_le fun X ↦ ?_
  have hterm (κ : Fin 4) (y : Site (nn h m k (j + 1))) :
      ‖ntr ((Qstep h m k j V (single1 μ s X) κ y - Qstep h m k j 1 (single1 μ s X) κ y) * Z κ y)‖ ≤
        if y ∈ readers hj s κ then ε * ‖X‖ * M else 0 := by
    by_cases hb : BoxBond (up h m k j y) h κ μ s
    · rw [ite_eq_left (mem_readers_of_boxBond hj hb)]
      exact (norm_ntr_mul_le_opNorm _ _).trans
        (mul_le_mul (hV κ y hb X) (hZ κ y hb) (norm_nonneg _) (by positivity))
    · have h0 : ∀ ν z, BoxBond (up h m k j y) h κ ν z → single1 μ s X ν z = 0 := fun ν z hz ↦
        single1_apply_of_ne X fun e ↦ hb (by
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
          exact hz)
      rw [Qstep_apply_eq_zero hj V h0, Qstep_apply_eq_zero hj 1 h0, sub_self, zero_mul, ntr,
        Matrix.trace_zero, mul_zero, norm_zero]
      split_ifs <;> positivity
  rw [mul_sub, ntr_sub, ntr_mul_QstepT, ntr_mul_QstepT, ← mul_sub, norm_mul, norm_pow,
    Complex.norm_natCast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [← sum_sub_distrib, ← ntr_sub, ← sub_mul]
  calc _ ≤ ∑ κ, ∑ y, if y ∈ readers hj s κ then ε * ‖X‖ * M else 0 :=
        norm_sum_le_of_le _ fun κ _ ↦ norm_sum_le_of_le _ fun y _ ↦ hterm κ y
    _ ≤ ∑ _κ : Fin 4, 2 * (ε * ‖X‖ * M) := by
        refine sum_le_sum fun κ _ ↦ ?_
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_two) (by positivity)
    _ = 8 * (ε * M) * ‖X‖ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-! ### The square of the average -/

/-- **The square of a one-step average** (Supplement, `lem:average-square`). There are numbers
`c > 0` and `C`, which depend on `N` and `L = 2h + 1` only, with the following property. Let
`b = (s, μ)` be a bond of `T^{(j)}`, and let `V = e^{iA}` with `‖A‖ ≤ δ ≤ c` on the boxes of the
bonds `(y, κ)` of `T^{(j+1)}` whose averages read `b` (these boxes lie within the distance `2L` of
`b`, `RelativeAverage.dinf_le_of_inBoxB`). If `‖Y(b') - Y(b)‖ ≤ K` for the bonds `b'` in the
direction `μ` within the distance `2L`, and `‖Y(b')‖ ≤ M` for all the bonds `b'` within it, then
`‖((Q(V)ᵀQ(V) - 1)Y)(b)‖ ≤ K + C δ M`. In the Supplement `j` is the finest scale of run B, `A` is
`a_{-1}` times its form, and `δ = α a_{-1}/a_j`. -/
theorem exists_norm_QstepT_Qstep_sub_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ (V : Config N (nn h m k j)) (A Y : Form1 N (nn h m k j)) (μ : Fin 4)
        (s : Site (nn h m k j)) {δ K M : ℝ}, 0 ≤ δ → δ ≤ c → 0 ≤ M →
      (∀ κ y, (Bm (up h m k j y) h s ∨ Bp (up h m k j y) h κ s) →
        ∀ ν z, BoxBond (up h m k j y) h κ ν z → V ν z = expU (Complex.I • A ν z) ∧ ‖A ν z‖ ≤ δ) →
      (∀ z, dinf z s ≤ 2 * (2 * h + 1) → ‖Y μ z - Y μ s‖ ≤ K) →
      (∀ ν z, dinf z s ≤ 2 * (2 * h + 1) → ‖Y ν z‖ ≤ M) →
      ‖QstepT h m k j V (Qstep h m k j V Y) μ s - Y μ s‖ ≤ K + C * δ * M := by
  classical
  obtain ⟨c, C, hc, hC, hpert⟩ := exists_norm_Qlin_sub_Qlin_one_le N h
  refine ⟨c, C + 8 * N * (2 * h + 1 : ℕ) ^ 4 * C * (1 + C * c), hc, by positivity, ?_⟩
  intro m k j hj hn V A Y μ s δ K M hδ hδc hM hV hK hY
  -- the boxes of the bonds which read `(s, μ)` lie within the distance `2L`
  have hbox {κ : Fin 4} {y : Site (nn h m k (j + 1))}
      (hs : Bm (up h m k j y) h s ∨ Bp (up h m k j y) h κ s) {ν : Fin 4} {z : Site (nn h m k j)}
      (hz : BoxBond (up h m k j y) h κ ν z) : dinf z s ≤ 2 * (2 * h + 1) :=
    (dinf_le_of_inBoxB hz.1 hs).trans (by omega)
  have hE {κ : Fin 4} {y : Site (nn h m k (j + 1))}
      (hs : Bm (up h m k j y) h s ∨ Bp (up h m k j y) h κ s) {B : Form1 N (nn h m k j)} {M' : ℝ}
      (hM' : 0 ≤ M') (hB : ∀ ν z, dinf z s ≤ 2 * (2 * h + 1) → ‖B ν z‖ ≤ M') :
      ‖Qstep h m k j V B κ y - Qstep h m k j 1 B κ y‖ ≤ C * δ * M' :=
    hpert hn V A B _ κ hδ hδc hM' (fun ν z hz ↦ hV κ y hs ν z hz)
      fun ν z hz ↦ hB ν z (hbox hs hz)
  -- `Q(V)Y` at the bonds which read `(s, μ)`
  have hQ (κ : Fin 4) (y : Site (nn h m k (j + 1))) (hb : BoxBond (up h m k j y) h κ μ s) :
      ‖Qstep h m k j V Y κ y‖ ≤ (1 + C * c) * M := by
    have h₁ : ‖Qstep h m k j 1 Y κ y‖ ≤ M := by
      rw [Qstep_apply, Qlin_congr (by omega) (V' := 1)
        (B' := fun ν z ↦ if dinf z s ≤ 2 * (2 * h + 1) then Y ν z else 0) (fun _ _ _ ↦ rfl)
        fun ν z hz ↦ (ite_eq_left (hbox hb.1 hz)).symm]
      refine norm_Qstep_one_apply_le (fun ν z ↦ ?_) κ y
      split_ifs with hz
      · exact hY ν z hz
      · simpa using hM
    calc ‖Qstep h m k j V Y κ y‖ ≤ ‖Qstep h m k j 1 Y κ y‖ +
          ‖Qstep h m k j V Y κ y - Qstep h m k j 1 Y κ y‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ M + C * c * M := add_le_add h₁ ((hE hb.1 hM hY).trans (by gcongr))
      _ = (1 + C * c) * M := by ring
  have h₁ := norm_QstepT_one_Qstep_one_sub_le hj Y μ s hK
  have h₂ : ‖QstepT h m k j 1 (Qstep h m k j V Y - Qstep h m k j 1 Y) μ s‖ ≤ C * δ * M := by
    rw [QstepT_one_apply hj, ← sub_zero ((_ : ℂ) • _)]
    refine norm_inv_smul_sum_sub_le (Nat.succ_pos _) (card_range _) fun t ht ↦ ?_
    rw [sub_zero]
    exact hE (mem_box_blockIndex_sub hj μ s (mem_range.1 ht)) hM hY
  have h₃ := norm_QstepT_sub_QstepT_one_le hj (V := V) (μ := μ) (s := s) (ε := C * δ)
    (by positivity) (by positivity) (fun κ y hb X ↦ hE hb.1 (norm_nonneg X) fun ν z _ ↦
      norm_single1_apply_le μ s X ν z) hQ
  have e : QstepT h m k j V (Qstep h m k j V Y) μ s - Y μ s =
      (QstepT h m k j 1 (Qstep h m k j 1 Y) μ s - Y μ s) +
        QstepT h m k j 1 (Qstep h m k j V Y - Qstep h m k j 1 Y) μ s +
        (QstepT h m k j V (Qstep h m k j V Y) μ s - QstepT h m k j 1 (Qstep h m k j V Y) μ s) := by
    rw [map_sub, Pi.sub_apply, Pi.sub_apply]
    abel
  rw [e]
  refine (norm_add₃_le.trans (add_le_add (add_le_add h₁ h₂) h₃)).trans_eq ?_
  ring

end MultiscaleAverages

end CoreLean
