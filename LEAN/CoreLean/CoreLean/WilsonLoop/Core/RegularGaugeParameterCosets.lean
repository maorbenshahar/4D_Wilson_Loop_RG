import CoreLean.WilsonLoop.Core.RegularGaugeParameter
import CoreLean.WilsonLoop.Core.StepOperatorsTransport

/-!
# Off the invariant vectors, the regular gauge parameter gives the operators of the step

Supplement `S-sec:symbols`, "Cosets".  Let a finite group `K` act on a pair `d` by transports
`(e₀ k, e₁ k, e_𝐁 k, e_L k)` of the pair to itself (`PairConcrete.Data.Transport`), which
intertwine its Hessian and fix a current `c`: on the torus, the translations `T_p` which fix a
configuration and a current.  The operators of the step then commute with the action, so that they
preserve the vectors `v` with `∑_k e k v = 0` (`sumKer`), in which the Bloch blocks of the cosets
`𝒪 ≠ ℤp` lie.  Where `Σ` vanishes on these `0`-forms (as it does for translations), the regular
gauge parameter `φ̃ = (D^*D + Σ)⁻¹ D^*` is the source's `φ = (D^*D)ᴰ D^*` there
(`Data.gaugeParameterReg_apply_eq_gaugeParameter_apply`), and so are the operators built from
them: `h_φ̃ = h_φ` and `K_φ̃(U, c) = K_φ(U, c)` there, although their forms differ off these
vectors, because the forms are invariant and an invariant form pairs a fixed vector with a vector
of `sumKer` to `0` (`bilin_apply_eq_of_eqOn_sumKer`); then `G₁(U, c)⁻¹`, `G₁(U, c)` and
`(Q G₁(U, c) Q^*)ᴰ - 𝖺` agree there, the compressed Drazin inverses being determined on the
invariant subspaces on which the compressed operators built with `φ̃` are injective
(`CompressedInverse.cdrazin_apply_eq_of_eqOn`).

## Main definitions

* `CoreLean.sumKer e`: the vectors `v` with `∑_k e k v = 0`, for a finite family `e` of
  endomorphisms.

## Main statements

* `CoreLean.map_mem_sumKer`: a map intertwining two families maps `sumKer` into `sumKer`.
* `CoreLean.Representation.mem_sumKer_iff_averageMap_eq_zero`: for a representation, `sumKer` is
  the kernel of the averaging map.
* `CoreLean.bilin_apply_eq_zero_of_mem_sumKer`, `bilin_apply_eq_of_eqOn_sumKer`: an invariant
  bilinear form pairs a fixed vector with a vector of `sumKer` to `0`, and two invariant forms
  of a group action which agree on `sumKer × sumKer` agree on `V × sumKer` and on `sumKer × V`.
* `CoreLean.PairConcrete.symOp_apply_eq_of_forall`: the symmetric operators of two forms agree at
  a vector at which the forms agree with every vector, on both sides.
* `CoreLean.PairConcrete.Data.Transport.gaugeParameterReg_map`: `φ̃` is intertwined by a transport
  which intertwines `Σ`.
* `CoreLean.PairConcrete.Data.stepG1With_gaugeParameterReg_apply_eq`,
  `Data.blockOperatorOf_stepG1With_gaugeParameterReg_apply_eq`: **on `sumKer`, `G₁(U, c)` and
  `(Q G₁(U, c) Q^*)ᴰ - 𝖺` built with `φ̃` are those of the step.**

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:current-terms`(b), `S-eq:g-one-inverse`.
-/

open LinearMap (BilinForm)

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The vectors whose sum over a finite family vanishes -/

section SumKer

variable {K R V W : Type*} [Fintype K]

section Semiring

variable [Semiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- **The vectors whose sum over a finite family `e` of endomorphisms vanishes**,
`{v | ∑_k e k v = 0}`.  For the translations `T_p = ker ψ₀` of a torus, the Bloch blocks of the
cosets `𝒪 ≠ ℤp` lie in it (Supplement `S-sec:symbols`, "Cosets"). -/
def sumKer (e : K → V →ₗ[R] V) : Submodule R V :=
  LinearMap.ker (∑ k, e k)

theorem mem_sumKer {e : K → V →ₗ[R] V} {v : V} : v ∈ sumKer e ↔ ∑ k, e k v = 0 := by
  rw [sumKer, LinearMap.mem_ker, LinearMap.sum_apply]

/-- **A map which intertwines two families maps the vectors of zero sum to vectors of zero sum.** -/
theorem map_mem_sumKer {e : K → V →ₗ[R] V} {e' : K → W →ₗ[R] W} {f : V →ₗ[R] W}
    (hf : ∀ k v, f (e k v) = e' k (f v)) {v : V} (hv : v ∈ sumKer e) : f v ∈ sumKer e' := by
  rw [mem_sumKer] at hv ⊢
  simp_rw [← hf, ← map_sum, hv, map_zero]

end Semiring

variable [Field R] [CharZero R] [AddCommGroup V] [Module R V] {e : K → V →ₗ[R] V}

/-- **An invariant bilinear form pairs a fixed vector with a vector of zero sum to `0`**:
`|K| β(u, w) = ∑_k β(e_k u, e_k w) = β(u, ∑_k e_k w) = 0`. -/
theorem bilin_apply_eq_zero_of_mem_sumKer [Nonempty K] {β : V →ₗ[R] V →ₗ[R] R}
    (hβ : ∀ k u v, β (e k u) (e k v) = β u v) {u w : V} (hu : ∀ k, e k u = u)
    (hw : w ∈ sumKer e) : β u w = 0 := by
  have h : ∑ _k : K, β u w = 0 := by
    calc ∑ _k : K, β u w = ∑ k, β u (e k w) := Finset.sum_congr rfl fun k _ ↦ by
          rw [← hβ k, hu]
      _ = 0 := by rw [← map_sum, mem_sumKer.1 hw, map_zero]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

variable [AddCommGroup K] (he : ∀ k k' v, e (k + k') v = e k (e k' v))
include he

omit [CharZero R] in
/-- **The average over a group action is fixed by the action.** -/
theorem apply_average_eq (k : K) (u : V) :
    e k ((Fintype.card K : R)⁻¹ • ∑ k', e k' u) = (Fintype.card K : R)⁻¹ • ∑ k', e k' u := by
  rw [map_smul, map_sum]
  simp_rw [← he]
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft k) fun k' ↦ e k' u

/-- **A vector minus its average has zero sum.** -/
theorem sub_average_mem_sumKer (u : V) :
    u - (Fintype.card K : R)⁻¹ • ∑ k', e k' u ∈ sumKer e := by
  rw [mem_sumKer]
  simp only [map_sub, Finset.sum_sub_distrib, apply_average_eq he, Finset.sum_const,
    Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := K))), one_smul, sub_self]

/-- **Two invariant forms which agree on the vectors of zero sum agree on `V × sumKer`**, for a
group action: a vector is its average, which is fixed, plus a vector of zero sum, and an invariant
form pairs a fixed vector with a vector of zero sum to `0` (`bilin_apply_eq_zero_of_mem_sumKer`). -/
theorem bilin_apply_eq_of_eqOn_sumKer {β β' : V →ₗ[R] V →ₗ[R] R}
    (hβ : ∀ k u v, β (e k u) (e k v) = β u v) (hβ' : ∀ k u v, β' (e k u) (e k v) = β' u v)
    (heq : ∀ u ∈ sumKer e, ∀ w ∈ sumKer e, β u w = β' u w) (u : V) {w : V}
    (hw : w ∈ sumKer e) : β u w = β' u w := by
  set a := (Fintype.card K : R)⁻¹ • ∑ k', e k' u
  have ha : ∀ k, e k a = a := fun k ↦ apply_average_eq he k u
  rw [← sub_add_cancel u a, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    heq _ (sub_average_mem_sumKer he u) w hw, bilin_apply_eq_zero_of_mem_sumKer hβ ha hw,
    bilin_apply_eq_zero_of_mem_sumKer hβ' ha hw]

/-- `bilin_apply_eq_of_eqOn_sumKer` with the vector of zero sum on the left. -/
theorem bilin_apply_eq_of_eqOn_sumKer' {β β' : V →ₗ[R] V →ₗ[R] R}
    (hβ : ∀ k u v, β (e k u) (e k v) = β u v) (hβ' : ∀ k u v, β' (e k u) (e k v) = β' u v)
    (heq : ∀ u ∈ sumKer e, ∀ w ∈ sumKer e, β u w = β' u w) {w : V} (hw : w ∈ sumKer e)
    (u : V) : β w u = β' w u :=
  bilin_apply_eq_of_eqOn_sumKer (β := β.flip) (β' := β'.flip) he (fun k u v ↦ hβ k v u)
    (fun k u v ↦ hβ' k v u) (fun u hu w hw ↦ heq w hw u hu) u hw

end SumKer

/-- **For a representation of a finite group, the vectors of zero sum are the kernel of the
averaging map** (`Representation.averageMap`). -/
theorem Representation.mem_sumKer_iff_averageMap_eq_zero {k G V : Type*} [Field k] [Group G]
    [Fintype G] [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    [Invertible (Fintype.card G : k)] {v : V} :
    v ∈ sumKer (fun g ↦ ρ g) ↔ ρ.averageMap v = 0 := by
  simp [mem_sumKer, Representation.averageMap, GroupAlgebra.average, map_sum,
    (isUnit_of_invertible (Fintype.card G : k)).ne_zero]

/-! ### Symmetric operators -/

namespace PairConcrete

/-- **The symmetric operators of two forms agree at a vector at which the forms agree with every
vector**, on both sides (`symOp_spec`). -/
theorem symOp_apply_eq_of_forall {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {BE : BilinForm ℂ E} (hE : BE.Nondegenerate) {β β' : BilinForm ℂ E} {w : E}
    (h : ∀ u, β w u = β' w u) (h' : ∀ u, β u w = β' u w) :
    symOp BE hE β w = symOp BE hE β' w := by
  refine sub_eq_zero.1 (hE.1 _ fun u ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, symOp_spec, symOp_spec, h, h', sub_self]

end PairConcrete

/-! ### The operators built with `φ̃` off the invariant vectors -/

namespace PairConcrete

namespace Data

open Lattices SequenceIndex MultiscaleAverages ConcretePairing SequenceAverages SequenceOperators
  CompressedInverse CriticalSequence

variable {S : SeqDom} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "F0" => Form0 N (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)

/-- **`φ̃ = (D^*D + Σ)⁻¹ D^*` is intertwined by a transport which intertwines `Σ`**:
`φ̃(d') e₁ = e₀ φ̃(d)` (as `Transport.gaugeParameter_map`, with upstream's compressed inverse,
`CompressedInverse.cinv_conj`).  The translations intertwine `Σ` (`sumConst_translateForm0`). -/
theorem Transport.gaugeParameterReg_map {d d' : Data S N} {e₀ : F0 ≃ₗ[ℂ] F0} {e₁ : F1 ≃ₗ[ℂ] F1}
    {eB : (BPt S → Mat) ≃ₗ[ℂ] (BPt S → Mat)} {eL : (LBond S → Mat) ≃ₗ[ℂ] (LBond S → Mat)}
    (ht : d.Transport hG d' e₀ e₁ eB eL) (hsum : ∀ l, sumConst (e₀ l) = e₀ (sumConst l))
    (A : F1) : d'.gaugeParameterReg hG (e₁ A) = e₀ (d.gaugeParameterReg hG A) := by
  have hDD : Ds1L (aC S) d'.U ∘ₗ D0L (aC S) d'.U + sumConst =
      e₀.conj (Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U + sumConst) :=
    (e₀.eq_conj_iff).2 fun l ↦ by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, ht.D0L_map, ht.Ds1L_map, hsum,
        map_add]
  rw [gaugeParameterReg, gaugeParameterReg, LinearMap.comp_apply, LinearMap.comp_apply,
    ht.Ds1L_map, hDD, (e₀.eq_conj_iff).2 ht.piF0_map, cinv_conj, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply]

/-! #### A finite group of transports of a pair to itself -/

variable {d : Data S N} {K : Type*} [AddCommGroup K] [Fintype K]
  {e₀ : K → Form0 N (SequenceAverages.N0 S) ≃ₗ[ℂ] Form0 N (SequenceAverages.N0 S)}
  {e₁ : K → Form1 N (SequenceAverages.N0 S) ≃ₗ[ℂ] Form1 N (SequenceAverages.N0 S)}
  {eB : K → (BPt S → Matrix (Fin N) (Fin N) ℂ) ≃ₗ[ℂ] (BPt S → Matrix (Fin N) (Fin N) ℂ)}
  {eL : K → (LBond S → Matrix (Fin N) (Fin N) ℂ) ≃ₗ[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
  (ht : ∀ k, d.Transport hG d (e₀ k) (e₁ k) (eB k) (eL k))
  (he₁ : ∀ k k' A, e₁ (k + k') A = e₁ k (e₁ k' A))
  (hhess : ∀ k A, hessLin (aC S) hG (aC_ne S) d.U (e₁ k A) =
    e₁ k (hessLin (aC S) hG (aC_ne S) d.U A))
  (hsum : ∀ k l, sumConst (e₀ k l) = e₀ k (sumConst l))
  (hsum0 : ∀ l ∈ sumKer (R := ℂ) fun k ↦
    (e₀ k : Form0 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S)),
    sumConst l = 0)
  (hK0 : IsUnit (ckern (piF0 hG d.ΩD) (Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U + sumConst)))
  {c : Form1 N (SequenceAverages.N0 S)} (hc : ∀ k, e₁ k c = c)

omit [AddCommGroup K] in
include ht hsum0 hK0 in
/-- **On the `1`-forms of zero sum, `φ̃ = φ`**: `D^*` maps them to `0`-forms of zero sum, on which
`Σ` vanishes (`gaugeParameterReg_apply_eq_gaugeParameter_apply`). -/
theorem gaugeParameterReg_apply_eq_of_mem_sumKer {A : F1}
    (hA : A ∈ sumKer (R := ℂ) fun k ↦ (e₁ k : F1 →ₗ[ℂ] F1)) :
    d.gaugeParameterReg hG A = d.gaugeParameter hG A :=
  gaugeParameterReg_apply_eq_gaugeParameter_apply
    (W := sumKer (R := ℂ) fun k ↦ (e₀ k : F0 →ₗ[ℂ] F0))
    (fun _ hl ↦ map_mem_sumKer (fun k l ↦ (ht k).piF0_map l) hl)
    (fun _ hl ↦ map_mem_sumKer (f := Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U)
      (fun k l ↦ by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, (ht k).D0L_map,
        (ht k).Ds1L_map]) hl)
    hsum0 hK0 (map_mem_sumKer (fun k A ↦ (ht k).Ds1L_map A) hA)

include ht he₁ hhess hsum hsum0 hK0 hc in
/-- **On the `1`-forms of zero sum, `G₁(U, c)⁻¹` built with `φ̃` is that of the step**:
`h_φ̃ = h_φ` and `K_φ̃(U, c) = K_φ(U, c)` there.  Their forms agree on pairs of forms of zero sum
(`gaugeParameterReg_apply_eq_of_mem_sumKer`), and are invariant
(`Transport.gaugeInvariantHessianFormWith_map`, `Transport.hessianDifferenceFormWith_map`), so
that they agree as soon as one of the two forms has zero sum (`bilin_apply_eq_of_eqOn_sumKer`). -/
theorem stepG1InvWith_gaugeParameterReg_apply_eq {A : F1}
    (hA : A ∈ sumKer (R := ℂ) fun k ↦ (e₁ k : F1 →ₗ[ℂ] F1)) :
    d.stepG1InvWith hG (d.gaugeParameterReg hG) c A = d.stepG1Inv hG c A := by
  have hφ := fun {A} (hA : A ∈ sumKer (R := ℂ) fun k ↦ (e₁ k : F1 →ₗ[ℂ] F1)) ↦
    gaugeParameterReg_apply_eq_of_mem_sumKer ht hsum0 hK0 hA
  have he : ∀ k k' A, (e₁ (k + k') : F1 →ₗ[ℂ] F1) A = e₁ k (e₁ k' A) := he₁
  have hreg := fun k ↦ (ht k).gaugeParameterReg_map (hsum k)
  have hpar := fun k ↦ (ht k).gaugeParameter_map
  -- the gauge invariant part of the Hessian
  have hh : d.gaugeInvariantHessianWith hG (d.gaugeParameterReg hG) A =
      d.gaugeInvariantHessianWith hG (d.gaugeParameter hG) A := by
    have hinv (φ : F1 →ₗ[ℂ] F0) (hφk : ∀ k A, φ (e₁ k A) = e₀ k (φ A)) (k : K) (u v : F1) :
        d.gaugeInvariantHessianFormWith hG φ (e₁ k u) (e₁ k v) =
          d.gaugeInvariantHessianFormWith hG φ u v :=
      (ht k).gaugeInvariantHessianFormWith_map (hφk k) (hhess k) u v
    have heq : ∀ u ∈ sumKer (R := ℂ) fun k ↦ (e₁ k : F1 →ₗ[ℂ] F1),
        ∀ w ∈ sumKer (R := ℂ) fun k ↦ (e₁ k : F1 →ₗ[ℂ] F1),
        d.gaugeInvariantHessianFormWith hG (d.gaugeParameterReg hG) u w =
          d.gaugeInvariantHessianFormWith hG (d.gaugeParameter hG) u w := fun u hu w hw ↦ by
      rw [gaugeInvariantHessianFormWith_apply, gaugeInvariantHessianFormWith_apply, hφ hu, hφ hw]
    exact symOp_apply_eq_of_forall _
      (bilin_apply_eq_of_eqOn_sumKer' he (hinv _ hreg) (hinv _ hpar) heq hA)
      (bilin_apply_eq_of_eqOn_sumKer he (hinv _ hreg) (hinv _ hpar) heq · hA)
  -- the Hessian difference
  have hK : d.hessianDifferenceWith (d.gaugeParameterReg hG) c A =
      d.hessianDifferenceWith (d.gaugeParameter hG) c A := by
    have hinv (φ : F1 →ₗ[ℂ] F0) (hφk : ∀ k A, φ (e₁ k A) = e₀ k (φ A)) (k : K) (u v : F1) :
        WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) φ (d.hessianDefectForm c) (e₁ k u)
          (e₁ k v) =
          WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) φ (d.hessianDefectForm c) u v := by
      have := (ht k).hessianDifferenceFormWith_map (hφk k) c u v
      rwa [hc] at this
    have heq : ∀ u ∈ sumKer (R := ℂ) fun k ↦ (e₁ k : F1 →ₗ[ℂ] F1),
        ∀ w ∈ sumKer (R := ℂ) fun k ↦ (e₁ k : F1 →ₗ[ℂ] F1),
        WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) (d.gaugeParameterReg hG)
            (d.hessianDefectForm c) u w =
          WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) (d.gaugeParameter hG)
            (d.hessianDefectForm c) u w := fun u hu w hw ↦ by
      rw [WilsonLoop.hessianDifferenceForm_apply, WilsonLoop.hessianDifferenceForm_apply, hφ hu,
        hφ hw]
    simp only [hessianDifferenceWith, LinearMap.comp_apply, symOpLinear_apply]
    exact symOp_apply_eq_of_forall _
      (bilin_apply_eq_of_eqOn_sumKer' he (hinv _ hreg) (hinv _ hpar) heq hA)
      (bilin_apply_eq_of_eqOn_sumKer he (hinv _ hreg) (hinv _ hpar) heq · hA)
  simp only [← stepG1InvWith_gaugeParameter, stepG1InvWith, stepDefectWith, LinearMap.add_apply,
    LinearMap.sub_apply, hh, hK]

omit [AddCommGroup K] [Fintype K] in
include ht hhess hc in
/-- **`G₁(U, c)⁻¹` built with an intertwined gauge parameter commutes with the action**, at a
fixed current (`Transport.stepG1InvWith_map`). -/
theorem stepG1InvWith_map_of_fixed {φ : F1 →ₗ[ℂ] F0} (hφk : ∀ k A, φ (e₁ k A) = e₀ k (φ A))
    (k : K) (A : F1) :
    d.stepG1InvWith hG φ c (e₁ k A) = e₁ k (d.stepG1InvWith hG φ c A) := by
  have := (ht k).stepG1InvWith_map (hφk k) (hhess k) c A
  rwa [hc] at this

omit [AddCommGroup K] [Fintype K] in
include ht hhess hc in
/-- **`G₁(U, c)` built with an intertwined gauge parameter commutes with the action**, at a fixed
current (`Transport.stepG1With_eq`). -/
theorem stepG1With_map_of_fixed {φ : F1 →ₗ[ℂ] F0} (hφk : ∀ k A, φ (e₁ k A) = e₀ k (φ A))
    (k : K) (A : F1) :
    d.stepG1With hG φ c (e₁ k A) = e₁ k (d.stepG1With hG φ c A) := by
  have h := LinearMap.congr_fun ((ht k).stepG1With_eq (hφk k) (hhess k) c) (e₁ k A)
  rwa [hc, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at h

include ht he₁ hhess hsum hsum0 hK0 hc in
/-- **On the `1`-forms of zero sum, `G₁(U, c)` built with `φ̃` is that of the step**, where the
compressed `G₁(U, c)⁻¹` built with `φ̃` is invertible: both compressed Drazin inverses are
determined on the invariant subspace of the forms of zero sum, on which the two operators agree
(`stepG1InvWith_gaugeParameterReg_apply_eq`, `CompressedInverse.cdrazin_apply_eq_of_eqOn`). -/
theorem stepG1With_gaugeParameterReg_apply_eq
    (hK1 : IsUnit (ckern (piF1 hG d.ΩD) (d.stepG1InvWith hG (d.gaugeParameterReg hG) c)))
    {A : F1} (hA : A ∈ sumKer (R := ℂ) fun k ↦ (e₁ k : F1 →ₗ[ℂ] F1)) :
    d.stepG1With hG (d.gaugeParameterReg hG) c A = d.stepG1 hG c A := by
  rw [← stepG1With_gaugeParameter, stepG1With, stepG1With]
  have hreg := stepG1InvWith_map_of_fixed ht hhess hc (φ := d.gaugeParameterReg hG)
    fun k ↦ (ht k).gaugeParameterReg_map (hsum k)
  have hpar := stepG1InvWith_map_of_fixed ht hhess hc (φ := d.gaugeParameter hG)
    fun k ↦ (ht k).gaugeParameter_map
  refine cdrazin_apply_eq_of_eqOn (T := d.stepG1InvWith hG (d.gaugeParameterReg hG) c)
    (T' := d.stepG1InvWith hG (d.gaugeParameter hG) c) (piF1_idem hG d.ΩD)
    (fun _ hx ↦ map_mem_sumKer (fun k x ↦ (ht k).piF1_map x) hx)
    (fun _ hx ↦ map_mem_sumKer (fun k x ↦ ?_) hx) (fun _ hx ↦ map_mem_sumKer (fun k x ↦ ?_) hx)
    (fun _ hx _ ↦ ?_) (fun _ _ hx hTx ↦ eq_zero_of_isUnit_ckern hK1 hx hTx) hA
  · apply hreg
  · apply hpar
  · rw [stepG1InvWith_gaugeParameterReg_apply_eq ht he₁ hhess hsum hsum0 hK0 hc hx,
      stepG1InvWith_gaugeParameter]

include ht he₁ hhess hsum hsum0 hK0 hc in
/-- **On the functions on the bonds of the layers of zero sum, `(Q G₁(U, c) Q^*)ᴰ - 𝖺` built with
`φ̃` is that of the step** (Supplement `S-sec:symbols`, "Cosets"), where the compressed
`G₁(U, c)⁻¹` and `Q G₁(U, c) Q^*` built with `φ̃` are invertible: `Q^*` maps them to `1`-forms of
zero sum, on which the two `G₁(U, c)` agree (`stepG1With_gaugeParameterReg_apply_eq`), and the
compressed Drazin inverses are determined there (`CompressedInverse.cdrazin_apply_eq_of_eqOn`). -/
theorem blockOperatorOf_stepG1With_gaugeParameterReg_apply_eq
    (hK1 : IsUnit (ckern (piF1 hG d.ΩD) (d.stepG1InvWith hG (d.gaugeParameterReg hG) c)))
    (hKL : IsUnit (ckern (piFun hG (LBond S)) (Qseq S d.inN d.log d.U ∘ₗ
      d.stepG1With hG (d.gaugeParameterReg hG) c ∘ₗ QseqStar S d.inN d.log d.U)))
    {μ : LBond S → Mat}
    (hμ : μ ∈ sumKer (R := ℂ) fun k ↦ (eL k : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat))) :
    blockOperatorOf hG S d (d.stepG1With hG (d.gaugeParameterReg hG) c) μ =
      blockOperatorOf hG S d (d.stepG1 hG c) μ := by
  have hQ {φ : F1 →ₗ[ℂ] F0} (hφk : ∀ k A, φ (e₁ k A) = e₀ k (φ A)) (k : K)
      (ν : LBond S → Mat) :
      (Qseq S d.inN d.log d.U ∘ₗ d.stepG1With hG φ c ∘ₗ QseqStar S d.inN d.log d.U) (eL k ν) =
        eL k ((Qseq S d.inN d.log d.U ∘ₗ d.stepG1With hG φ c ∘ₗ QseqStar S d.inN d.log d.U) ν) := by
    simp only [LinearMap.comp_apply, (ht k).QseqStar_map, stepG1With_map_of_fixed ht hhess hc hφk,
      (ht k).Qseq_map]
  have hreg := hQ (φ := d.gaugeParameterReg hG) fun k ↦ (ht k).gaugeParameterReg_map (hsum k)
  have hpar := hQ (φ := d.gaugeParameter hG) fun k ↦ (ht k).gaugeParameter_map
  rw [← stepG1With_gaugeParameter, blockOperatorOf, blockOperatorOf, LinearMap.sub_apply,
    LinearMap.sub_apply, sub_left_inj]
  refine cdrazin_apply_eq_of_eqOn
    (T := Qseq S d.inN d.log d.U ∘ₗ d.stepG1With hG (d.gaugeParameterReg hG) c ∘ₗ
      QseqStar S d.inN d.log d.U)
    (T' := Qseq S d.inN d.log d.U ∘ₗ d.stepG1With hG (d.gaugeParameter hG) c ∘ₗ
      QseqStar S d.inN d.log d.U) (piFun_idem hG (LBond S))
    (fun _ hx ↦ map_mem_sumKer (fun k x ↦ (ht k).piL_map x) hx)
    (fun _ hx ↦ map_mem_sumKer (fun k x ↦ ?_) hx) (fun _ hx ↦ map_mem_sumKer (fun k x ↦ ?_) hx)
    (fun _ hx _ ↦ ?_) (fun _ _ hx hTx ↦ eq_zero_of_isUnit_ckern hKL hx hTx) hμ
  · apply hreg
  · apply hpar
  · have hQs : QseqStar S d.inN d.log d.U _ ∈ sumKer (R := ℂ) fun k ↦ (e₁ k : F1 →ₗ[ℂ] F1) :=
      map_mem_sumKer (fun k ν ↦ (ht k).QseqStar_map ν) hx
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      stepG1With_gaugeParameterReg_apply_eq ht he₁ hhess hsum hsum0 hK0 hc hK1 hQs,
      stepG1With_gaugeParameter]

end Data

end PairConcrete

end CoreLean
