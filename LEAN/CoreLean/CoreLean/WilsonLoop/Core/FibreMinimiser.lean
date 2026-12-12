import CoreLean.WilsonLoop.Core.AliasMinimiser
import CoreLean.WilsonLoop.Core.MinimalSymbol

/-!
# The minimiser on one fibre

Core `prop:momentum-space`(iv) computes the minimal form `⟨B, Δ_k B⟩` fibre by fibre: on the
fibre `{p + l}_l` of a momentum `p ≠ 0` of `T^{(k)}`, the minimum of
`F(a) = ½ Σ_l Σ_{μν} |∂_μ(p + l) a_ν(l) - ∂_ν(p + l) a_μ(l)|²` over the families `a` of amplitudes
at the aliases with the average `Σ_l u_k(p + l) v_μ(p + l) a_μ(l) = b_μ` is
`Δ̂_k(p)[b] = ½ Σ_{μν} σ_{μν}(p) |∂¹_μ(p) b_ν - ∂¹_ν(p) b_μ|²`.  Upstream proves this as
`MomentumMinimal.fibre_min` (an abstract fibre) and `MomentumSymbols.fibre_minimum` (the fibre of
the symbols), with the minimiser only asserted to exist.  This file names the minimiser and proves
that it is one:

* `MomentumMinimal.fibreMinimiser`: the explicit minimiser `a_*(l) = Δ(l)⁻¹ \overline{w(l)} λ̂ +
  α(l) ∂(l)` of the proof of `fibre_min` (Supplement `S-lem:alias-summability`(ii)), with
  `MomentumMinimal.adm_fibreMinimiser` (it is admissible), `Fq_fibreMinimiser_le` (it minimises
  `F`) and `Fq_fibreMinimiser` (`F(a_*) = V`), on an abstract fibre;
* `MomentumMinimal.isLeast_Fq`: upstream's `fibre_min` as a least element, `V` the least value of
  `F` on the admissible families;
* `WilsonLoop.isLeast_Fq_aliasDsym`, `WilsonLoop.VF_aliasDsym_aliasWeight`: upstream's
  `fibre_minimum` as a least element, with the least value the weighted wedge norm
  `½ Σ_{μν} σ_{μν}(p) |∂¹_μ(p) b_ν - ∂¹_ν(p) b_μ|²` (`weightedWedgeNormSq`), and so `V` for the
  fibre of `p` is that weighted wedge norm;
* `WilsonLoop.fibreAverage r p a`, `WilsonLoop.fibreEnergy r p a`: the average and the energy of a
  family of amplitudes at the aliases `m ∈ box r` of `p`, for `L^k = 2r + 1`;
* `WilsonLoop.weightedWedgeNormSq_le_fibreEnergy`: `½ Σ_{μν} σ_{μν}(p) |∂¹_μ b_ν - ∂¹_ν b_μ|² ≤
  F(a)` for every `a` with the average `b`;
* `WilsonLoop.aliasMinimiser_eq_fibreMinimiser`: the minimiser `â_*` of
  `S-lem:alias-summability`(ii) (`aliasMinimiser`) is `fibreMinimiser` for the fibre of `p`
  (`aliasDsym`, `aliasWeight`);
* `WilsonLoop.fibreAverage_aliasMinimiser`,
  `WilsonLoop.fibreEnergy_aliasMinimiser_eq_weightedWedgeNormSq`: `â_*` has the average `b` and the
  energy `½ Σ_{μν} σ_{μν}(p) |∂¹_μ b_ν - ∂¹_ν b_μ|²`: it is upstream's minimiser of
  `fibre_minimum`, named;
* `WilsonLoop.isLeast_fibreEnergy_weightedWedgeNormSq`: the weighted wedge norm is the least energy
  of the families with the average `b` (Core `eq:minimal-form` on one fibre).

The statements `re_minimalSymbol_form_le_fibreEnergy`, `fibreEnergy_aliasMinimiser` and
`isLeast_fibreEnergy` are the same with the value written `Δ̂_k(p)[b] = Re (b^* Δ̂_k(p) b)`
(`re_minimalSymbol_form`).

## Implementation notes

The proof of `Fq_fibreMinimiser_le` is the dual-vector argument of upstream's `fibre_min`, which
proves the same facts inside an existential.  It is not derived from `fibre_min`: that would add
the hypothesis `u(l₀) ≠ 0`, which the minimality does not need.  Restating `fibre_min` with the
explicit minimiser (an upstream candidate) would make the two one proof.  The value `F(a_*) = V`
and the value `V = ½ Σ σ_{μν} |∂¹_μ b_ν - ∂¹_ν b_μ|²` of the fibre of `p` follow from the
uniqueness of least elements, against upstream's `fibre_min` and `fibre_minimum`, rather than by
computation.

## References

* Core `prop:momentum-space`(iv), `eq:minimal-form`.
* Supplement `S-lem:alias-summability`(ii).
-/

open Finset Matrix CoreLean.MomentumSymbols

noncomputable section

namespace CoreLean.MomentumMinimal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Minimiser

variable (D w : ι → Fin 4 → ℂ) (d b : Fin 4 → ℂ) (u : ι → ℝ) (l0 : ι)

/-- **`τ = S⁻¹ Σ_λ \overline{∂¹_λ} b_λ / φ_λ`** of the minimiser on a fibre (`σ` of Supplement
`S-lem:alias-summability`(ii)). -/
def fibreTau : ℂ :=
  (∑ μ, starRingEnd ℂ (d μ) * b μ / (phiF D w μ : ℂ)) / (SF D w d : ℂ)

/-- **`λ̂_μ = φ_μ⁻¹ (b_μ - τ ∂¹_μ)`** of the minimiser on a fibre (Supplement
`S-lem:alias-summability`(ii)). -/
def fibreAmp (μ : Fin 4) : ℂ :=
  (b μ - fibreTau D w d b * d μ) / (phiF D w μ : ℂ)

/-- **The minimiser on a fibre** (the minimiser of the proof of upstream's `fibre_min`, Supplement
`S-lem:alias-summability`(ii)): `a_*(l) = Δ(l)⁻¹ \overline{w(l)} λ̂ + α(l) ∂(l)`, with
`α(l₀) = τ / u(l₀)` and `α(l) = 0` for `l ≠ l₀`. -/
def fibreMinimiser : ι → Fin 4 → ℂ := fun l μ ↦
  starRingEnd ℂ (w l μ) * fibreAmp D w d b μ / (nsq (D l) : ℂ) +
    (if l = l0 then fibreTau D w d b / (u l0 : ℂ) else 0) * D l μ

variable {D w d b u}

omit [DecidableEq ι] in
/-- `b = φ λ̂ + τ ∂¹`. -/
theorem eq_phiF_mul_fibreAmp_add (hφ : ∀ μ, 0 < phiF D w μ) (μ : Fin 4) :
    b μ = (phiF D w μ : ℂ) * fibreAmp D w d b μ + fibreTau D w d b * d μ := by
  have : (phiF D w μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hφ μ).ne'
  simp only [fibreAmp]
  field_simp
  ring

omit [DecidableEq ι] in
/-- `λ̂ ⊥ ∂¹`: `Σ_μ \overline{∂¹_μ} λ̂_μ = 0`. -/
theorem ip_fibreAmp (hφ : ∀ μ, 0 < phiF D w μ) (hS : 0 < SF D w d) :
    ip d (fibreAmp D w d b) = 0 := by
  have hφC (μ : Fin 4) : (phiF D w μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hφ μ).ne'
  have hSC : (SF D w d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS.ne'
  have hS' : (SF D w d : ℂ) = ∑ μ, starRingEnd ℂ (d μ) * d μ / (phiF D w μ : ℂ) := by
    unfold SF
    push_cast
    exact sum_congr rfl fun μ _ ↦ by rw [conj_mul_self']
  have e : ip d (fibreAmp D w d b) = (∑ μ, starRingEnd ℂ (d μ) * b μ / (phiF D w μ : ℂ)) -
      fibreTau D w d b * SF D w d := by
    rw [hS', mul_sum, ← sum_sub_distrib]
    unfold ip fibreAmp
    exact sum_congr rfl fun μ _ ↦ by have := hφC μ; field_simp
  rw [e, fibreTau]
  field_simp
  ring

/-- **The minimiser is admissible**: `Σ_l w_μ(l) a_{*,μ}(l) = b_μ`. -/
theorem adm_fibreMinimiser (hΔ : ∀ l, 0 < nsq (D l)) (hφ : ∀ μ, 0 < phiF D w μ)
    (hwd : ∀ l μ, w l μ * D l μ = (u l : ℂ) * d μ) (hu0 : u l0 ≠ 0) :
    Adm w b (fibreMinimiser D w d b u l0) := by
  intro μ
  have hΔC (l : ι) : (nsq (D l) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hΔ l).ne'
  have hu0C : (u l0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu0
  have e1 : ∑ l, w l μ * fibreMinimiser D w d b u l0 l μ =
      fibreAmp D w d b μ * (phiF D w μ : ℂ) +
        ∑ l, (if l = l0 then fibreTau D w d b / (u l0 : ℂ) else 0) * (w l μ * D l μ) := by
    simp only [fibreMinimiser, mul_add, sum_add_distrib]
    congr 1
    · unfold phiF
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [← mul_conj' (w l μ)]
      have := hΔC l
      field_simp
    · exact sum_congr rfl fun l _ ↦ by ring
  rw [e1]
  simp only [hwd, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [eq_phiF_mul_fibreAmp_add (d := d) (b := b) hφ μ]
  field_simp

/-- **The minimiser minimises** `F(a) = ½ Σ_l Σ_{μν} |∂_μ(l) a_ν(l) - ∂_ν(l) a_μ(l)|²` among the
admissible families (the dual-vector argument of upstream's `fibre_min`): with
`v(l) = \overline{w(l)} λ̂ ⊥ ∂(l)`, `F(a_*) = Σ_l |v(l)|²/Δ(l) = Σ_μ φ_μ |λ̂_μ|² ≤ F(a)`. -/
theorem Fq_fibreMinimiser_le (hΔ : ∀ l, 0 < nsq (D l)) (hφ : ∀ μ, 0 < phiF D w μ)
    (hS : 0 < SF D w d) (hwd : ∀ l μ, w l μ * D l μ = (u l : ℂ) * d μ) (a : ι → Fin 4 → ℂ)
    (ha : Adm w b a) : Fq D (fibreMinimiser D w d b u l0) ≤ Fq D a := by
  set φ := phiF D w
  set τ := fibreTau D w d b
  set c := fibreAmp D w d b
  set v : ι → Fin 4 → ℂ := fun l μ ↦ starRingEnd ℂ (w l μ) * c μ
  set Q : ℝ := ∑ μ, φ μ * ‖c μ‖ ^ 2
  have hdc : ip d c = 0 := ip_fibreAmp hφ hS
  -- `v(l) ⊥ ∂(l)`
  have hDv (l : ι) : ip (D l) (v l) = 0 := by
    have e : ip (D l) (v l) = (u l : ℂ) * ip d c := by
      unfold ip
      rw [mul_sum]
      refine sum_congr rfl fun μ _ ↦ ?_
      have h := congrArg (starRingEnd ℂ) (hwd l μ)
      simp only [map_mul, Complex.conj_ofReal] at h
      calc starRingEnd ℂ (D l μ) * v l μ =
          (starRingEnd ℂ (w l μ) * starRingEnd ℂ (D l μ)) * c μ := by simp only [v]; ring
        _ = (u l : ℂ) * (starRingEnd ℂ (d μ) * c μ) := by rw [h]; ring
    rw [e, hdc, mul_zero]
  -- `λ̂^* b = Q`
  have hcb : ip c b = (Q : ℂ) := by
    have e : ip c b = ∑ μ, (φ μ : ℂ) * (starRingEnd ℂ (c μ) * c μ) +
        τ * starRingEnd ℂ (ip d c) := by
      unfold ip
      simp only [map_sum, map_mul, Complex.conj_conj, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun μ _ ↦ ?_
      conv_lhs => rw [eq_phiF_mul_fibreAmp_add (d := d) (b := b) hφ μ]
      ring
    rw [e, hdc, map_zero, mul_zero, add_zero]
    simp only [Q]
    push_cast
    exact sum_congr rfl fun μ _ ↦ by rw [conj_mul_self']
  -- `Σ_l |v(l)|²/Δ(l) = Q`
  have hsum2 : ∑ l, nsq (v l) / nsq (D l) = Q := by
    simp only [nsq, v, norm_mul, Complex.norm_conj, mul_pow, sum_div, Q]
    rw [sum_comm]
    refine sum_congr rfl fun μ _ ↦ ?_
    simp only [φ]
    unfold phiF
    rw [sum_mul]
    exact sum_congr rfl fun l _ ↦ by simp only [nsq]; ring
  -- `F(a_*) = Q`
  have hval : Fq D (fibreMinimiser D w d b u l0) = Q := by
    rw [← hsum2, Fq_eq_sum_wedgeNormSq]
    refine sum_congr rfl fun l _ ↦ ?_
    -- `a_*(l) = Δ(l)⁻¹ v(l) + α(l) ∂(l)`, and the wedge norm does not see the multiples of `∂(l)`
    have e : fibreMinimiser D w d b u l0 l = (nsq (D l) : ℂ)⁻¹ • v l +
        (if l = l0 then τ / (u l0 : ℂ) else 0) • D l := by
      ext μ
      simp only [fibreMinimiser, v, c, τ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, wedgeNormSq_add_smul_right, wedgeNormSq_smul_right, wedgeNormSq_eq_nsq_mul_nsq (hDv l),
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (nsq_nonneg _)]
    have := (hΔ l).ne'
    field_simp
  -- `Q ≤ F(a)`
  rw [hval, Fq_eq]
  have hsum1 : ∑ l, ip (v l) (a l) = ip c b := by
    unfold ip
    simp only [v, map_mul, Complex.conj_conj]
    rw [sum_comm]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [← ha μ, mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  calc Q = 2 * (ip c b).re - Q := by rw [hcb, Complex.ofReal_re]; ring
    _ = ∑ l, (2 * (ip (v l) (a l)).re - nsq (v l) / nsq (D l)) := by
        rw [sum_sub_distrib, ← mul_sum, ← Complex.re_sum, hsum1, hsum2]
    _ ≤ _ := sum_le_sum fun l _ ↦ key (D l) (a l) (v l) (hΔ l) (hDv l)

omit [DecidableEq ι] in
/-- **The minimum on a fibre** (Core `prop:momentum-space`(iv); upstream's `fibre_min` as a least
element): `V = ½ Σ_{μν} |∂¹_μ b_ν - ∂¹_ν b_μ|² / (S φ_μ φ_ν)` (`VF`) is the least value of `F` on
the admissible families. -/
theorem isLeast_Fq (hΔ : ∀ l, 0 < nsq (D l)) (hφ : ∀ μ, 0 < phiF D w μ) (hS : 0 < SF D w d)
    (hwd : ∀ l μ, w l μ * D l μ = (u l : ℂ) * d μ) (hu0 : u l0 ≠ 0) :
    IsLeast (Fq D '' {a | Adm w b a}) (VF D w d b) := by
  classical
  obtain ⟨hle, a, ha, hval⟩ := fibre_min D w d b u hΔ hφ hS hwd l0 hu0
  exact ⟨⟨a, ha, hval⟩, by rintro _ ⟨a, ha, rfl⟩; exact hle a ha⟩

/-- **The value of the minimiser** (Core `prop:momentum-space`(iv)): `F(a_*) = V`. -/
theorem Fq_fibreMinimiser (hΔ : ∀ l, 0 < nsq (D l)) (hφ : ∀ μ, 0 < phiF D w μ)
    (hS : 0 < SF D w d) (hwd : ∀ l μ, w l μ * D l μ = (u l : ℂ) * d μ) (hu0 : u l0 ≠ 0) :
    Fq D (fibreMinimiser D w d b u l0) = VF D w d b := by
  have h := isLeast_Fq (b := b) l0 hΔ hφ hS hwd hu0
  obtain ⟨a, ha, hval⟩ := h.1
  exact le_antisymm (hval ▸ Fq_fibreMinimiser_le l0 hΔ hφ hS hwd a ha)
    (h.2 ⟨_, adm_fibreMinimiser l0 hΔ hφ hwd hu0, rfl⟩)

end Minimiser

end CoreLean.MomentumMinimal

namespace CoreLean.WilsonLoop

open MomentumMinimal

/-! ### The fibre of a momentum -/

section Fibre

variable (r : ℕ) (p : Fin 4 → ℝ)

/-- **The average of a family of amplitudes at the aliases of `p`** (Core
`prop:momentum-space`(iv)):
`Σ_l u_k(p + l) v_μ(p + l) a_μ(l)` over the aliases `l = 2πm`, `m ∈ box r`, of `p`, for
`L^k = 2r + 1`: the amplitude of `Q_k A` for `A = Σ_l a(l) e^{i(p+l)·x}`. -/
def fibreAverage (a : (Fin 4 → ℤ) → Fin 4 → ℂ) (μ : Fin 4) : ℂ :=
  ∑ m ∈ box r, (uk (2 * r + 1) (shift p m) : ℂ) * vs (2 * r + 1) (shift p m μ) * a m μ

/-- **The energy of a family of amplitudes at the aliases of `p`** (Core `prop:momentum-space`(iv)):
`F(a) = ½ Σ_l Σ_{μν} |∂_μ(p + l) a_ν(l) - ∂_ν(p + l) a_μ(l)|² = Σ_l ‖∂(p + l) ∧ a(l)‖²` over the
aliases `l = 2πm`, `m ∈ box r`, of `p`, for `L^k = 2r + 1` (`wedgeNormSq`): `⟨∂A, ∂A⟩` per unit
volume for `A = Σ_l a(l) e^{i(p+l)·x}`. -/
def fibreEnergy (a : (Fin 4 → ℤ) → Fin 4 → ℂ) : ℝ :=
  ∑ m ∈ box r, wedgeNormSq (dsym (2 * r + 1) (shift p m)) (a m)

/-- The difference symbols `∂(p + l)` at the aliases `l = 2πm`, `m ∈ box r`, of `p`: the symbols
`D` of the fibre of `p` as an abstract fibre of `MomentumMinimal`. -/
def aliasDsym (l : box r) : Fin 4 → ℂ :=
  dsym (2 * r + 1) (shift p l)

/-- The weights `w_μ(p + l) = u_k(p + l) v_μ(p + l)` at the aliases `l = 2πm`, `m ∈ box r`, of `p`:
the weights `w` of the fibre of `p` as an abstract fibre of `MomentumMinimal`. -/
def aliasWeight (l : box r) (μ : Fin 4) : ℂ :=
  (uk (2 * r + 1) (shift p l) : ℂ) * vs (2 * r + 1) (shift p l μ)

variable {r p}

/-- The average depends only on the amplitudes at the aliases `m ∈ box r`. -/
theorem fibreAverage_congr {a a' : (Fin 4 → ℤ) → Fin 4 → ℂ} (h : ∀ m ∈ box r, a m = a' m) :
    fibreAverage r p a = fibreAverage r p a' := by
  ext μ
  exact sum_congr rfl fun m hm ↦ by rw [h m hm]

/-- The energy depends only on the amplitudes at the aliases `m ∈ box r`. -/
theorem fibreEnergy_congr {a a' : (Fin 4 → ℤ) → Fin 4 → ℂ} (h : ∀ m ∈ box r, a m = a' m) :
    fibreEnergy r p a = fibreEnergy r p a' :=
  sum_congr rfl fun m hm ↦ by rw [h m hm]

/-- The average as the sum `Σ_l w(l) a(l)` of the abstract fibre (`MomentumMinimal.Adm`). -/
theorem fibreAverage_eq_sum (a : (Fin 4 → ℤ) → Fin 4 → ℂ) (μ : Fin 4) :
    fibreAverage r p a μ = ∑ l : box r, aliasWeight r p l μ * a l μ := by
  rw [fibreAverage, ← sum_coe_sort]
  rfl

/-- The energy as the energy `F(a)` of the abstract fibre (`MomentumMinimal.Fq`). -/
theorem fibreEnergy_eq_Fq (a : (Fin 4 → ℤ) → Fin 4 → ℂ) :
    fibreEnergy r p a = Fq (aliasDsym r p) fun l ↦ a l := by
  rw [fibreEnergy, Fq_eq_sum_wedgeNormSq, ← sum_coe_sort]
  rfl

/-- `|∂(p + l)|² = Δ(p + l)`. -/
theorem nsq_aliasDsym (l : box r) : nsq (aliasDsym r p l) = Del (2 * r + 1) (shift p l) :=
  nsq_dsym _ (by omega) _

/-- The `φ_μ` of the fibre of `p` is upstream's `φ_μ(p)` (`MomentumSymbols.phi`). -/
theorem phiF_aliasDsym_aliasWeight (μ : Fin 4) :
    phiF (aliasDsym r p) (aliasWeight r p) μ = phi r μ p := by
  rw [phiF, phi, ← sum_coe_sort (box r)]
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [nsq_aliasDsym, aliasWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs]

/-- `w_μ(p + l) ∂_μ(p + l) = u_k(p + l) ∂¹_μ(p)` (`MomentumSymbols.vs_mul_diff_shift`). -/
theorem aliasWeight_mul_aliasDsym (l : box r) (μ : Fin 4) :
    aliasWeight r p l μ * aliasDsym r p l μ = (uk (2 * r + 1) (shift p l) : ℂ) * d1sym p μ := by
  rw [aliasWeight, aliasDsym, dsym, d1sym, mul_assoc]
  exact congrArg _ (vs_mul_diff_shift _ (by omega) _ _)

/-- `τ` of the fibre of `p` is `σ` of `S-lem:alias-summability`(ii) (`aliasSigma`). -/
theorem fibreTau_alias (c : Fin 4 → ℂ) :
    fibreTau (aliasDsym r p) (aliasWeight r p) (d1sym p) c = aliasSigma r p c := by
  simp only [fibreTau, SF, aliasSigma, phiF_aliasDsym_aliasWeight]

/-- `λ̂` of the fibre of `p` is that of `S-lem:alias-summability`(ii) (`aliasAmplitude`). -/
theorem fibreAmp_alias (c : Fin 4 → ℂ) :
    fibreAmp (aliasDsym r p) (aliasWeight r p) (d1sym p) c = aliasAmplitude r p c := by
  ext μ
  simp only [fibreAmp, aliasAmplitude, fibreTau_alias, phiF_aliasDsym_aliasWeight]

/-- **The minimiser of `S-lem:alias-summability`(ii) is the minimiser of the fibre of `p`**:
`â_*(l) = a_*(l)` (`MomentumMinimal.fibreMinimiser`) for the fibre of `p` with `l₀ = 0`. -/
theorem aliasMinimiser_eq_fibreMinimiser (c : Fin 4 → ℂ) {m : Fin 4 → ℤ} (hm : m ∈ box r) :
    aliasMinimiser r p c m = fibreMinimiser (aliasDsym r p) (aliasWeight r p) (d1sym p) c
      (fun l ↦ uk (2 * r + 1) (shift p l)) ⟨0, zero_mem_box r⟩ ⟨m, hm⟩ := by
  ext μ
  simp only [aliasMinimiser, fibreMinimiser, fibreAmp_alias, fibreTau_alias, nsq_aliasDsym,
    Subtype.mk.injEq, shift_zero, aliasWeight, map_mul, Complex.conj_ofReal]
  rfl

variable (r) in
/-- `Δ(p + l) > 0` at the aliases of `p ∈ [-π, π]^4 \ {0}` (`Del_shift_pos`): the hypothesis `hΔ`
of `MomentumMinimal.fibre_min` for the fibre of `p`. -/
theorem nsq_aliasDsym_pos (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) (l : box r) :
    0 < nsq (aliasDsym r p l) := by
  rw [nsq_aliasDsym]
  exact Del_shift_pos r hp hp0 l.2

variable (r) in
/-- `φ_μ > 0` for the fibre of `p ∈ [-π, π]^4 \ {0}` (`phi_pos`): the hypothesis `hφ` of
`MomentumMinimal.fibre_min`. -/
theorem phiF_aliasDsym_aliasWeight_pos (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) (μ : Fin 4) :
    0 < phiF (aliasDsym r p) (aliasWeight r p) μ := by
  rw [phiF_aliasDsym_aliasWeight]
  exact phi_pos r μ hp hp0

variable (r) in
/-- `S = Σ_λ |∂¹_λ(p)|²/φ_λ > 0` for the fibre of `p ∈ [-π, π]^4 \ {0}`: the hypothesis `hS` of
`MomentumMinimal.fibre_min`. -/
theorem SF_aliasDsym_aliasWeight_pos (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) :
    0 < SF (aliasDsym r p) (aliasWeight r p) (d1sym p) := by
  obtain ⟨ν, hν⟩ : ∃ ν, d1sym p ν ≠ 0 := by
    by_contra! h
    have := Del0_pos hp hp0
    rw [← nsq_d1sym] at this
    simp [nsq, h] at this
  have hφ := phiF_aliasDsym_aliasWeight_pos r hp hp0
  exact sum_pos' (fun μ _ ↦ div_nonneg (sq_nonneg _) (hφ μ).le)
    ⟨ν, mem_univ _, div_pos (by positivity) (hφ ν)⟩

variable (r) in
/-- `u_k(p) ≠ 0` for `p ∈ [-π, π]^4` (`uk_ne_zero`), at the alias `l₀ = 0` of `p`: the hypothesis
`hu0` of `MomentumMinimal.fibre_min` for the fibre of `p`. -/
theorem uk_shift_zero_ne_zero (hp : ∀ μ, |p μ| ≤ Real.pi) : uk (2 * r + 1) (shift p 0) ≠ 0 := by
  rw [shift_zero]
  exact uk_ne_zero (by omega) hp

variable (r) in
/-- **The minimum on the fibre of `p`** (Core `prop:momentum-space`(iv), `eq:minimal-form` on one
fibre; upstream's `fibre_minimum` as a least element): for `p ∈ [-π, π]^4 \ {0}`, the least energy
`F(a)` of the families `a` of amplitudes at the aliases `l ∈ box r` of `p` with the average `b` is
`½ Σ_{μν} σ_{μν}(p) |∂¹_μ(p) b_ν - ∂¹_ν(p) b_μ|²`, the weighted wedge norm of `∂¹(p)` and `b`. -/
theorem isLeast_Fq_aliasDsym (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) (b : Fin 4 → ℂ) :
    IsLeast (Fq (aliasDsym r p) '' {a | Adm (aliasWeight r p) b a})
      (weightedWedgeNormSq (fun μ ν ↦ sigma r μ ν p) (d1sym p) b) := by
  obtain ⟨hle, a, ha, hval⟩ := fibre_minimum r hp hp0 b
  exact ⟨⟨a, ha, hval⟩, by rintro _ ⟨a, ha, rfl⟩; exact hle a ha⟩

variable (r) in
/-- **The value `V` of the fibre of `p`** (the proof of Core `prop:momentum-space`(iv), with
`σ_{μν} = (S φ_μ φ_ν)⁻¹`): `V = ½ Σ_{μν} σ_{μν}(p) |∂¹_μ(p) b_ν - ∂¹_ν(p) b_μ|²` for
`p ∈ [-π, π]^4 \ {0}`.  Both are the least energy (`MomentumMinimal.isLeast_Fq`,
`isLeast_Fq_aliasDsym`). -/
theorem VF_aliasDsym_aliasWeight (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) (b : Fin 4 → ℂ) :
    VF (aliasDsym r p) (aliasWeight r p) (d1sym p) b =
      weightedWedgeNormSq (fun μ ν ↦ sigma r μ ν p) (d1sym p) b :=
  (isLeast_Fq (u := fun l : box r ↦ uk (2 * r + 1) (shift p l)) ⟨0, zero_mem_box r⟩
    (nsq_aliasDsym_pos r hp hp0) (phiF_aliasDsym_aliasWeight_pos r hp hp0)
    (SF_aliasDsym_aliasWeight_pos r hp hp0) aliasWeight_mul_aliasDsym
    (uk_shift_zero_ne_zero r hp)).unique (isLeast_Fq_aliasDsym r hp hp0 b)

variable (r p) in
/-- The minimal form is real: `star c ⬝ᵥ Δ̂_k(p) c` is the real number `Δ̂_k(p)[c]`
(`minimalSymbol_form`). -/
theorem ofReal_re_minimalSymbol_form (c : Fin 4 → ℂ) :
    (((star c ⬝ᵥ (minimalSymbol r p *ᵥ c)).re : ℝ) : ℂ) = star c ⬝ᵥ (minimalSymbol r p *ᵥ c) := by
  rw [minimalSymbol_form, Complex.ofReal_re]

variable (r) in
/-- **The minimal form is at most the energy** (Core `prop:momentum-space`(iv), upstream's
`fibre_minimum`): `½ Σ_{μν} σ_{μν}(p) |∂¹_μ(p) b_ν - ∂¹_ν(p) b_μ|² ≤ F(a)` for every family `a` of
amplitudes at the aliases of `p ∈ [-π, π]^4 \ {0}` with the average `b`. -/
theorem weightedWedgeNormSq_le_fibreEnergy (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0)
    (a : (Fin 4 → ℤ) → Fin 4 → ℂ) :
    weightedWedgeNormSq (fun μ ν ↦ sigma r μ ν p) (d1sym p) (fibreAverage r p a) ≤
      fibreEnergy r p a := by
  rw [fibreEnergy_eq_Fq]
  exact (isLeast_Fq_aliasDsym r hp hp0 _).2 ⟨_, fun μ ↦ (fibreAverage_eq_sum a μ).symm, rfl⟩

variable (r) in
/-- **The minimal form is at most the energy**, in the form `Δ̂_k(p)[b] ≤ F(a)`
(`weightedWedgeNormSq_le_fibreEnergy`, `re_minimalSymbol_form`). -/
theorem re_minimalSymbol_form_le_fibreEnergy (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0)
    (a : (Fin 4 → ℤ) → Fin 4 → ℂ) :
    (star (fibreAverage r p a) ⬝ᵥ (minimalSymbol r p *ᵥ fibreAverage r p a)).re ≤
      fibreEnergy r p a := by
  rw [re_minimalSymbol_form]
  exact weightedWedgeNormSq_le_fibreEnergy r hp hp0 a

variable (r) in
/-- **The minimiser has the average `b`** (the proof of Supplement `S-lem:alias-summability`(ii)):
`Σ_l u_k(p + l) v_μ(p + l) â_{*,μ}(l) = c_μ`, i.e. `Q_k A_* = c e^{ip·y}`, for
`p ∈ [-π, π]^4 \ {0}`. -/
theorem fibreAverage_aliasMinimiser (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) (c : Fin 4 → ℂ) :
    fibreAverage r p (aliasMinimiser r p c) = c := by
  have h := adm_fibreMinimiser (D := aliasDsym r p) (w := aliasWeight r p)
    (u := fun l : box r ↦ uk (2 * r + 1) (shift p l)) (b := c) ⟨0, zero_mem_box r⟩
    (nsq_aliasDsym_pos r hp hp0) (phiF_aliasDsym_aliasWeight_pos r hp hp0)
    aliasWeight_mul_aliasDsym (uk_shift_zero_ne_zero r hp)
  ext μ
  rw [fibreAverage_eq_sum, ← h μ]
  exact sum_congr rfl fun l _ ↦ by rw [aliasMinimiser_eq_fibreMinimiser c l.2]

variable (r) in
/-- **The minimiser has the energy `½ Σ_{μν} σ_{μν}(p) |∂¹_μ(p) c_ν - ∂¹_ν(p) c_μ|²`** (Core
`prop:momentum-space`(iv), the proof of Supplement `S-lem:alias-summability`(ii)) for
`p ∈ [-π, π]^4 \ {0}`: `F(â_*) = V` (`MomentumMinimal.Fq_fibreMinimiser`,
`VF_aliasDsym_aliasWeight`).  With `fibreAverage_aliasMinimiser` and
`weightedWedgeNormSq_le_fibreEnergy`, `â_*` is the minimiser of upstream's `fibre_minimum`. -/
theorem fibreEnergy_aliasMinimiser_eq_weightedWedgeNormSq (hp : ∀ μ, |p μ| ≤ Real.pi)
    (hp0 : p ≠ 0) (c : Fin 4 → ℂ) :
    fibreEnergy r p (aliasMinimiser r p c) =
      weightedWedgeNormSq (fun μ ν ↦ sigma r μ ν p) (d1sym p) c := by
  rw [fibreEnergy_eq_Fq, ← VF_aliasDsym_aliasWeight r hp hp0,
    ← Fq_fibreMinimiser (u := fun l : box r ↦ uk (2 * r + 1) (shift p l)) ⟨0, zero_mem_box r⟩
      (nsq_aliasDsym_pos r hp hp0) (phiF_aliasDsym_aliasWeight_pos r hp hp0)
      (SF_aliasDsym_aliasWeight_pos r hp hp0) aliasWeight_mul_aliasDsym
      (uk_shift_zero_ne_zero r hp)]
  exact congrArg _ (funext fun l ↦ aliasMinimiser_eq_fibreMinimiser c l.2)

variable (r) in
/-- **The minimiser has the energy `Δ̂_k(p)[c]`**
(`fibreEnergy_aliasMinimiser_eq_weightedWedgeNormSq`, `re_minimalSymbol_form`). -/
theorem fibreEnergy_aliasMinimiser (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) (c : Fin 4 → ℂ) :
    fibreEnergy r p (aliasMinimiser r p c) = (star c ⬝ᵥ (minimalSymbol r p *ᵥ c)).re := by
  rw [re_minimalSymbol_form]
  exact fibreEnergy_aliasMinimiser_eq_weightedWedgeNormSq r hp hp0 c

variable (r) in
/-- **The minimal form is the least energy** (Core `prop:momentum-space`(iv), `eq:minimal-form` on
one fibre): for `p ∈ [-π, π]^4 \ {0}`, `½ Σ_{μν} σ_{μν}(p) |∂¹_μ(p) c_ν - ∂¹_ν(p) c_μ|²` is the
least energy `F(a)` of the families `a` of amplitudes at the aliases of `p` with the average `c`,
attained at the minimiser `aliasMinimiser r p c`. -/
theorem isLeast_fibreEnergy_weightedWedgeNormSq (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0)
    (c : Fin 4 → ℂ) :
    IsLeast (fibreEnergy r p '' {a | fibreAverage r p a = c})
      (weightedWedgeNormSq (fun μ ν ↦ sigma r μ ν p) (d1sym p) c) := by
  refine ⟨⟨aliasMinimiser r p c, fibreAverage_aliasMinimiser r hp hp0 c,
    fibreEnergy_aliasMinimiser_eq_weightedWedgeNormSq r hp hp0 c⟩, ?_⟩
  rintro _ ⟨a, rfl, rfl⟩
  exact weightedWedgeNormSq_le_fibreEnergy r hp hp0 a

variable (r) in
/-- **The minimal form is the least energy**, in the form `Δ̂_k(p)[c]`
(`isLeast_fibreEnergy_weightedWedgeNormSq`, `re_minimalSymbol_form`). -/
theorem isLeast_fibreEnergy (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) (c : Fin 4 → ℂ) :
    IsLeast (fibreEnergy r p '' {a | fibreAverage r p a = c})
      (star c ⬝ᵥ (minimalSymbol r p *ᵥ c)).re := by
  rw [re_minimalSymbol_form]
  exact isLeast_fibreEnergy_weightedWedgeNormSq r hp hp0 c

end Fibre

end CoreLean.WilsonLoop
