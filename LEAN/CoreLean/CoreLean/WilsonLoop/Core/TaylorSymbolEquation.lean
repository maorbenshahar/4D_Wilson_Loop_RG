import CoreLean.WilsonLoop.Core.VertexChainRule
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormBilin

/-!
# The Taylor symbols of a composite and of the solution of an equation

Supplement `S-lem:top-taylor` (i), `S-sec:symbols` ("Symbols": "inverses ... are taken
fibrewise"): the configuration `U(τ)` in the Landau gauge is read through a map `B ↦ Φ(B)` of the
fields of the top lattice, `Φ(0) = 0`, which solves equations `F(Φ(B)) = Ψ(B)` with `F` a map of
the fields `z` of a finer lattice.  The coefficient of second order of `Φ` is then read off the
equation: the chain rule of the second order at the complex fields
(`complexFieldDeriv₂_comp`) gives

`Ψ̃₂[w, w'] = F̃₁[Φ̃₂[w, w']] + F̃₂[Φ̃₁[w], Φ̃₁[w']]`,

with `F̃₁ = DF(0)~`, `F̃₂ = D²F(0)~` the complex extensions of the derivatives of `F` at `0`
(`RealForm.extendHom`, `complexFDeriv₂`).  At the plane waves `w = ψ̄_q e_μ X`, `w' = ψ_q e_ν X` of
the top lattice the coefficients of first order are Bloch waves of `-q` and `q`, and that of second
order a Bloch wave of `0`, a field invariant under the translations; on it `F̃₁` acts through its
fibre `f₀` at the trivial character (`blochRestrict_complexFieldDeriv₂_comp`).  So, read on a
cell,

* **the composite** `Ψ = F ∘ Φ` has the symbol `f₀ φ₂(p) + f₂(p)[φ₁'(p), φ₁(p)]` of second order
  when `Φ` has the symbols `φ₁`, `φ₁'`, `φ₂` and the second derivative of `F` at the Bloch waves
  of `-q` and `q` has the bilinear symbol `f₂(p)` (`HasTaylorSymbolsAlong.isTorusSymbolAlong_comp`);
* **the solution of the equation** `F ∘ Φ = Ψ` has the symbol `t(ψ₂(p) - f₂(p)[φ₁'(p), φ₁(p)])` of
  second order when `Ψ` has the symbol `ψ₂(p)` and `t` is a left inverse of the fibre `f₀`
  (`isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq`): the fibre of the linearised equations at
  the momentum `0` is inverted, as the Supplement inverts the operators fibrewise.

## Main definitions

* `complexFDeriv₂ ez ew F`: the complex bilinear extension of the second derivative of `F` at `0`.

## Main statements

* `complexFieldDeriv_comp`, `complexFieldDeriv₂_comp`: the chain rule at the complex fields.
* `blochRestrict_complexFieldDeriv₂_comp`: the chain rule of the second order read on a cell.
* `isTorusSymbolAlong_complexFDeriv₂_complexFieldDeriv`: the symbol of `F̃₂[Φ̃₁[w], Φ̃₁[w']]`.
* `HasTaylorSymbolsAlong.isTorusSymbolAlong_comp`: **the symbol of second order of a composite**.
* `isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq`: **the symbol of second order of the
  solution of an equation**.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:top-taylor` (i), `S-sec:symbols` ("Symbols").
-/

open Filter Function Representation AddAction
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The chain rule at the complex fields -/

section ComplexDeriv

variable {β E Z Vz W Vw : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [AddCommGroup Vz] [Module ℂ Vz]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [AddCommGroup Vw] [Module ℂ Vw]
  (ez : RealForm Z Vz) (ew : RealForm W Vw)

/-- **The second derivative at `0` of a map `F : Z → W`, extended to the complex fields**:
`F̃₂[z̃, z̃']`, complex bilinear, with `F̃₂[z, z'] = (D²F(0)[z, z'])~` on the real fields
(`complexFDeriv₂_incl_incl`; `RealForm.extendHom₂`). -/
def complexFDeriv₂ (F : Z → W) : Vz →ₗ[ℂ] Vz →ₗ[ℂ] Vw :=
  ez.extendHom₂ ew (fderiv ℝ (fderiv ℝ F) 0).toLinearMap₁₂

@[simp]
theorem complexFDeriv₂_incl_incl (F : Z → W) (z z' : Z) :
    complexFDeriv₂ ez ew F (ez.incl z) (ez.incl z') = ew.incl (fderiv ℝ (fderiv ℝ F) 0 z z') :=
  RealForm.extendHom₂_incl_incl _ _ _ _ _

/-- **The derivative of first order of a composite** `b ↦ F(Φ(b))`, `Φ(0) = 0`, at the complex
field `w ⊗ X`: `Ψ̃₁[w ⊗ X] = F̃₁[Φ̃₁[w ⊗ X]]`, the chain rule read at the complex fields, with
`F̃₁ = DF(0)~` (`RealForm.extendHom`).  The map `Ψ` need only agree with the composite near `0`. -/
theorem complexFieldDeriv_comp {Ψ : (β → E) → W} {F : Z → W} {Φ : (β → E) → Z}
    (hΨ : Ψ =ᶠ[𝓝 0] fun b ↦ F (Φ b)) (hF : DifferentiableAt ℝ F 0)
    (hΦ : DifferentiableAt ℝ Φ 0) (hΦ₀ : Φ 0 = 0) (X : E) (w : β → ℂ) :
    complexFieldDeriv ew Ψ X w =
      ez.extendHom ew (fderiv ℝ F 0 : Z →ₗ[ℝ] W) (complexFieldDeriv ez Φ X w) := by
  have hd : fderiv ℝ Ψ 0 = (fderiv ℝ F 0).comp (fderiv ℝ Φ 0) := by
    rw [hΨ.fderiv_eq, show (fun b ↦ F (Φ b)) = F ∘ Φ from rfl,
      fderiv_comp 0 (by rw [hΦ₀]; exact hF) hΦ, hΦ₀]
  simp only [complexFieldDeriv_apply, map_sum, map_smul, RealForm.extendHom_incl, hd,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]

/-- **The derivative of second order of a composite** `b ↦ F(Φ(b))`, `Φ(0) = 0`, at the complex
fields `w ⊗ X`, `w' ⊗ X`: `Ψ̃₂[w, w'] = F̃₁[Φ̃₂[w, w']] + F̃₂[Φ̃₁[w], Φ̃₁[w']]`, the chain rule of
the second order (`fderiv_fderiv_comp_apply`) read at the complex fields. -/
theorem complexFieldDeriv₂_comp {Ψ : (β → E) → W} {F : Z → W} {Φ : (β → E) → Z}
    (hΨ : Ψ =ᶠ[𝓝 0] fun b ↦ F (Φ b)) (hF : ContDiffAt ℝ 2 F 0) (hΦ : ContDiffAt ℝ 2 Φ 0)
    (hΦ₀ : Φ 0 = 0) (X : E) (w w' : β → ℂ) :
    complexFieldDeriv₂ ew Ψ X w w' =
      ez.extendHom ew (fderiv ℝ F 0 : Z →ₗ[ℝ] W) (complexFieldDeriv₂ ez Φ X w w') +
        complexFDeriv₂ ez ew F (complexFieldDeriv ez Φ X w) (complexFieldDeriv ez Φ X w') := by
  have hd (u v : β → E) : fderiv ℝ (fderiv ℝ Ψ) 0 u v =
      fderiv ℝ F 0 (fderiv ℝ (fderiv ℝ Φ) 0 u v) +
        fderiv ℝ (fderiv ℝ F) 0 (fderiv ℝ Φ 0 u) (fderiv ℝ Φ 0 v) := by
    rw [hΨ.fderiv.fderiv_eq, add_comm]
    have := fderiv_fderiv_comp_apply (f := F) (g := Φ) (by rw [hΦ₀]; exact hF) hΦ u v
    rw [hΦ₀] at this
    exact this
  have h₂ : complexFDeriv₂ ez ew F (complexFieldDeriv ez Φ X w) (complexFieldDeriv ez Φ X w') =
      ∑ b, ∑ b', (w b * w' b') •
        ew.incl (fderiv ℝ (fderiv ℝ F) 0 (fderiv ℝ Φ 0 (Pi.single b X))
          (fderiv ℝ Φ 0 (Pi.single b' X))) := by
    simp only [complexFieldDeriv_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, complexFDeriv₂_incl_incl, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [h₂, complexFieldDeriv₂_apply, complexFieldDeriv₂_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [hd, map_add, smul_add, map_smul, RealForm.extendHom_incl]
  rfl

end ComplexDeriv

/-! ### The fibre at the trivial character -/

section FibreZero

/-- The label `0` has the momentum `0`. -/
@[simp]
theorem torusMomentum_zero {ι : Type*} {N : ℕ} : torusMomentum (0 : ι → ZMod N) = 0 := by
  ext
  simp

variable {ι : Type*} {l : Filter ι} {d : ℕ} {K : ι → ℕ} [∀ m, NeZero (K m)]
  {D D' V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {X Y : ι → Type*}
  [∀ m, AddAction (Fin d → ZMod (K m)) (X m)] [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
  {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
  {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}

/-- **The fibre at the trivial character is the symbol at `0`**: the plane wave of the label `0`
is the trivial character (`planeWave_zero_eq_zero`), of the momentum `0`. -/
theorem HasFibreSymbol.eventually_blochFibre_zero {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s) :
    ∀ᶠ m in l, blochFibre (c m) (c' m) (planeWave 0) (T m) = s 0 := by
  filter_upwards [h] with m hm
  rw [hm 0, torusMomentum_zero]

end FibreZero

/-! ### The chain rule of the second order on a cell -/

section Cell

variable {β E Z W H Dz Dw Yz Yw Z' W' : Type*} [Fintype β] [DecidableEq β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [AddCommGroup Z'] [Module ℂ Z'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup H] [AddAction H Yz] [AddAction H Yw]
  (cz : FundamentalChart H Dz Yz) (cw : FundamentalChart H Dw Yw) (ez : RealForm Z (Yz → Z'))
  (ew : RealForm W (Yw → W'))

/-- **The chain rule of the second order read on a cell**: if the coefficient of second order
`Φ̃₂[w, w']` of `Φ` is a Bloch wave of `ψ`, the values on the cell of that of the composite
`Ψ = F ∘ Φ` are those of `Φ̃₂[w, w']` under the fibre of `F̃₁` at `ψ`, plus those of
`F̃₂[Φ̃₁[w], Φ̃₁[w']]` (`complexFieldDeriv₂_comp`, `blochWave_blochRestrict`). -/
theorem blochRestrict_complexFieldDeriv₂_comp {Ψ : (β → E) → W} {F : Z → W} {Φ : (β → E) → Z}
    (hΨ : Ψ =ᶠ[𝓝 0] fun b ↦ F (Φ b)) (hF : ContDiffAt ℝ 2 F 0) (hΦ : ContDiffAt ℝ 2 Φ 0)
    (hΦ₀ : Φ 0 = 0) (X : E) (w w' : β → ℂ) {ψ : AddChar H ℂ}
    (h₂ : complexFieldDeriv₂ ez Φ X w w' ∈ (translation ℂ Z' H Yz).isotypic ψ) :
    blochRestrict ℂ cw (complexFieldDeriv₂ ew Ψ X w w') =
      blochFibre cz cw ψ (ez.extendHom ew (fderiv ℝ F 0 : Z →ₗ[ℝ] W))
          (blochRestrict ℂ cz (complexFieldDeriv₂ ez Φ X w w')) +
        blochRestrict ℂ cw
          (complexFDeriv₂ ez ew F (complexFieldDeriv ez Φ X w) (complexFieldDeriv ez Φ X w')) := by
  rw [complexFieldDeriv₂_comp ez ew hΨ hF hΦ hΦ₀, map_add, blochFibre_apply,
    blochWave_blochRestrict _ _ h₂]

end Cell

/-! ### The symbols of second order -/

section Symbols

attribute [local instance] AddAction.prodSnd

variable {Dz Dw E Z' W' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup Z']
  [Module ℂ Z'] [AddCommGroup W'] [Module ℂ W'] [Finite Dz] [Module.Finite ℂ Z']
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Yz Yw Z W : α → Type*}
  [∀ a, AddAction (Site (K a)) (Yz a)] [∀ a, AddAction (Site (K a)) (Yw a)]
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {cw : ∀ a, FundamentalChart (Site (K a)) Dw (Yw a)} {ez : ∀ a, RealForm (Z a) (Yz a → Z')}
  {ew : ∀ a, RealForm (W a) (Yw a → W')}
  {Φ : ∀ a, (Fin 4 × Site (K a) → E) → Z a} {F : ∀ a, Z a → W a}
  {Ψ : ∀ a, (Fin 4 × Site (K a) → E) → W a}
  {φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → E → Dz → Z'}
  {f₂ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (Dw → W')}

/-- **The symbol of `F̃₂[Φ̃₁[w], Φ̃₁[w']]`**: if the coefficients of first order of `Φ` at the
conjugate plane wave and at the plane wave of `q` are Bloch waves of `-q` and `q` whose values on
the cell have the symbols `φ₁'(p)`, `φ₁(p)`, and the second derivative of `F` at the Bloch waves of
`-q` and `q` has the bilinear symbol `f₂(p)` on the cell, then
`F̃₂[Φ̃₁[ψ̄_q e_μ X], Φ̃₁[ψ_q e_ν X]]` has the symbol `f₂(p)[φ₁'(p)_μ X, φ₁(p)_ν X]` on the cell
(`IsTorusSymbolAlong.linearMap_apply₂`, the values on the cell being a finite-dimensional
space). -/
theorem isTorusSymbolAlong_complexFDeriv₂_complexFieldDeriv
    (h₁ : ∀ ν X (ℓ : Module.Dual ℂ (Dz → Z')), IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cz a) (complexFieldDeriv (ez a) (Φ a) X
        (planeWaveField q (Pi.single ν 1))))) fun _ p ↦ ℓ (φ₁ p ν X))
    (h₁' : ∀ μ X (ℓ : Module.Dual ℂ (Dz → Z')), IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cz a) (complexFieldDeriv (ez a) (Φ a) X
        (star (planeWaveField q (Pi.single μ 1)))))) fun _ p ↦ ℓ (φ₁' p μ X))
    (hiso : ∀ᶠ a in l, ∀ q ν X, complexFieldDeriv (ez a) (Φ a) X
      (planeWaveField q (Pi.single ν 1)) ∈
        (translation ℂ Z' (Site (K a)) (Yz a)).isotypic (planeWave q))
    (hiso' : ∀ᶠ a in l, ∀ q μ X, complexFieldDeriv (ez a) (Φ a) X
      (star (planeWaveField q (Pi.single μ 1))) ∈
        (translation ℂ Z' (Site (K a)) (Yz a)).isotypic (planeWave (-q)))
    (hf₂ : ∀ u u' (ℓ : Module.Dual ℂ (Dw → W')), IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cw a) (complexFDeriv₂ (ez a) (ew a) (F a)
        (blochWave (cz a) (planeWave (-q)) u) (blochWave (cz a) (planeWave q) u'))))
      fun _ p ↦ ℓ (f₂ p u u'))
    (μ ν : Fin 4) (X : E) (ℓ : Module.Dual ℂ (Dw → W')) :
    IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cw a) (complexFDeriv₂ (ez a) (ew a) (F a)
        (complexFieldDeriv (ez a) (Φ a) X (star (planeWaveField q (Pi.single μ 1))))
        (complexFieldDeriv (ez a) (Φ a) X (planeWaveField q (Pi.single ν 1))))))
      fun _ p ↦ ℓ (f₂ p (φ₁' p μ X) (φ₁ p ν X)) := by
  refine (IsTorusSymbolAlong.linearMap_apply₂
    (L := fun a _ q ↦ ((complexFDeriv₂ (ez a) (ew a) (F a)).compl₁₂
      (blochWave (cz a) (planeWave (-q))) (blochWave (cz a) (planeWave q))).compr₂
        (ℓ ∘ₗ blochRestrict ℂ (cw a)))
    (g := fun _ p ↦ (f₂ p).compr₂ ℓ) (fun u u' ↦ hf₂ u u' ℓ) (h₁' μ X) (h₁ ν X)).congr' ?_
    fun _ _ ↦ rfl
  filter_upwards [hiso, hiso'] with a ha ha' q' q
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    blochWave_blochRestrict _ _ (ha q ν X), blochWave_blochRestrict _ _ (ha' q μ X)]

/-- **The symbol of second order of a composite** (Supplement `S-lem:top-taylor` (i),
`S-sec:symbols`, "Symbols"): if `Ψ_a = F_a ∘ Φ_a` near `0`, `Φ_a(0) = 0`, both of class `C²` at
`0`, the Taylor coefficients of `Φ` have the symbols `φ₁`, `φ₁'`, `φ₂` (`HasTaylorSymbolsAlong`),
the fibre of `F̃₁ = DF_a(0)~` at the trivial character is `f₀`, and the second derivative of `F`
at the Bloch waves of `-q` and `q` has the bilinear symbol `f₂(p)` on the cell, then the values on
the cell of the coefficient of second order of `Ψ` have the symbol
`f₀ φ₂(p)_{μν} X + f₂(p)[φ₁'(p)_μ X, φ₁(p)_ν X]` (`blochRestrict_complexFieldDeriv₂_comp`). -/
theorem HasTaylorSymbolsAlong.isTorusSymbolAlong_comp
    {φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E → Dz → Z'}
    (hΦ : HasTaylorSymbolsAlong l cz ez Φ φ₁ φ₁' φ₂)
    (hΨ : ∀ᶠ a in l, Ψ a =ᶠ[𝓝 0] fun b ↦ F a (Φ a b)) (hF : ∀ᶠ a in l, ContDiffAt ℝ 2 (F a) 0)
    (hΦ₂ : ∀ᶠ a in l, ContDiffAt ℝ 2 (Φ a) 0) (hΦ₀ : ∀ᶠ a in l, Φ a 0 = 0)
    {f₀ : (Dz → Z') →ₗ[ℂ] (Dw → W')}
    (hf₀ : ∀ᶠ a in l, blochFibre (cz a) (cw a) (planeWave 0)
      ((ez a).extendHom (ew a) (fderiv ℝ (F a) 0 : Z a →ₗ[ℝ] W a)) = f₀)
    (hf₂ : ∀ u u' (ℓ : Module.Dual ℂ (Dw → W')), IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cw a) (complexFDeriv₂ (ez a) (ew a) (F a)
        (blochWave (cz a) (planeWave (-q)) u) (blochWave (cz a) (planeWave q) u'))))
      fun _ p ↦ ℓ (f₂ p u u'))
    (μ ν : Fin 4) (X : E) (ℓ : Module.Dual ℂ (Dw → W')) :
    IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cw a) (complexFieldDeriv₂ (ew a) (Ψ a) X
        (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1)))))
      fun _ p ↦ ℓ (f₀ (φ₂ p μ ν X) + f₂ p (φ₁' p μ X) (φ₁ p ν X)) := by
  refine ((hΦ.symbol₂ μ ν X (ℓ ∘ₗ f₀)).add
    (isTorusSymbolAlong_complexFDeriv₂_complexFieldDeriv hΦ.symbol₁ hΦ.symbol₁'
      (.of_forall hΦ.mem_isotypic) (.of_forall hΦ.mem_isotypic') hf₂ μ ν X ℓ)).congr' ?_
    fun _ _ ↦ (map_add ℓ _ _).symm
  filter_upwards [hΨ, hF, hΦ₂, hΦ₀, hf₀] with a hΨa hFa hΦa hΦ₀a hf₀a q' q
  rw [blochRestrict_complexFieldDeriv₂_comp (cz a) (cw a) (ez a) (ew a) hΨa hFa hΦa hΦ₀a X _ _
    (hΦ.mem_isotypic₂ a q μ ν X), hf₀a, map_add, LinearMap.comp_apply]

/-- **The symbol of second order of the solution of an equation** (Supplement `S-lem:top-taylor`
(i), `S-sec:symbols`, "Symbols": "inverses ... are taken fibrewise"): let `F_a ∘ Φ_a = Ψ_a` near
`0`, `Φ_a(0) = 0`, both of class `C²` at `0`, where

* the coefficients of first order of `Φ` at the conjugate plane wave and at the plane wave of `q`
  are Bloch waves of `-q` and `q` whose values on the cell have the symbols `φ₁'`, `φ₁`, and the
  coefficient of second order at the pair is a Bloch wave of `0`;
* the fibre of `F̃₁ = DF_a(0)~` at the trivial character is `f₀`, with a left inverse `t`;
* the second derivative of `F` at the Bloch waves of `-q` and `q` has the bilinear symbol `f₂(p)`
  on the cell;
* the values on the cell of the coefficient of second order of `Ψ` have the symbol `ψ₂(p)`.

Then the values on the cell of the coefficient of second order of `Φ` have the symbol
`t(ψ₂(p)_{μν} X - f₂(p)[φ₁'(p)_μ X, φ₁(p)_ν X])`: on the cell,
`Ψ̃₂ = f₀ Φ̃₂ + F̃₂[Φ̃₁, Φ̃₁]` (`blochRestrict_complexFieldDeriv₂_comp`), and `t f₀ = 1`.  With the
symbols of first order and the Bloch-wave property this is `HasTaylorSymbolsAlong`. -/
theorem isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq
    (h₁ : ∀ ν X (ℓ : Module.Dual ℂ (Dz → Z')), IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cz a) (complexFieldDeriv (ez a) (Φ a) X
        (planeWaveField q (Pi.single ν 1))))) fun _ p ↦ ℓ (φ₁ p ν X))
    (h₁' : ∀ μ X (ℓ : Module.Dual ℂ (Dz → Z')), IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cz a) (complexFieldDeriv (ez a) (Φ a) X
        (star (planeWaveField q (Pi.single μ 1)))))) fun _ p ↦ ℓ (φ₁' p μ X))
    (hiso : ∀ᶠ a in l, ∀ q ν X, complexFieldDeriv (ez a) (Φ a) X
      (planeWaveField q (Pi.single ν 1)) ∈
        (translation ℂ Z' (Site (K a)) (Yz a)).isotypic (planeWave q))
    (hiso' : ∀ᶠ a in l, ∀ q μ X, complexFieldDeriv (ez a) (Φ a) X
      (star (planeWaveField q (Pi.single μ 1))) ∈
        (translation ℂ Z' (Site (K a)) (Yz a)).isotypic (planeWave (-q)))
    (hiso₂ : ∀ᶠ a in l, ∀ q μ ν X, complexFieldDeriv₂ (ez a) (Φ a) X
      (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1)) ∈
        (translation ℂ Z' (Site (K a)) (Yz a)).isotypic (planeWave 0))
    (hΨ : ∀ᶠ a in l, Ψ a =ᶠ[𝓝 0] fun b ↦ F a (Φ a b)) (hF : ∀ᶠ a in l, ContDiffAt ℝ 2 (F a) 0)
    (hΦ₂ : ∀ᶠ a in l, ContDiffAt ℝ 2 (Φ a) 0) (hΦ₀ : ∀ᶠ a in l, Φ a 0 = 0)
    {f₀ : (Dz → Z') →ₗ[ℂ] (Dw → W')}
    (hf₀ : ∀ᶠ a in l, blochFibre (cz a) (cw a) (planeWave 0)
      ((ez a).extendHom (ew a) (fderiv ℝ (F a) 0 : Z a →ₗ[ℝ] W a)) = f₀)
    (hf₂ : ∀ u u' (ℓ : Module.Dual ℂ (Dw → W')), IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cw a) (complexFDeriv₂ (ez a) (ew a) (F a)
        (blochWave (cz a) (planeWave (-q)) u) (blochWave (cz a) (planeWave q) u'))))
      fun _ p ↦ ℓ (f₂ p u u'))
    {ψ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E → Dw → W'}
    (hψ₂ : ∀ μ ν X (ℓ : Module.Dual ℂ (Dw → W')), IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cw a) (complexFieldDeriv₂ (ew a) (Ψ a) X
        (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1)))))
      fun _ p ↦ ℓ (ψ₂ p μ ν X))
    {t : (Dw → W') →ₗ[ℂ] (Dz → Z')} (ht : t ∘ₗ f₀ = LinearMap.id)
    (μ ν : Fin 4) (X : E) (ℓ : Module.Dual ℂ (Dz → Z')) :
    IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cz a) (complexFieldDeriv₂ (ez a) (Φ a) X
        (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1)))))
      fun _ p ↦ ℓ (t (ψ₂ p μ ν X - f₂ p (φ₁' p μ X) (φ₁ p ν X))) := by
  refine ((hψ₂ μ ν X (ℓ ∘ₗ t)).sub
    (isTorusSymbolAlong_complexFDeriv₂_complexFieldDeriv h₁ h₁' hiso hiso' hf₂ μ ν X
      (ℓ ∘ₗ t))).congr' ?_ fun _ _ ↦ by simp only [LinearMap.comp_apply, map_sub]
  filter_upwards [hΨ, hF, hΦ₂, hΦ₀, hf₀, hiso₂] with a hΨa hFa hΦa hΦ₀a hf₀a ha₂ q' q
  rw [blochRestrict_complexFieldDeriv₂_comp (cz a) (cw a) (ez a) (ew a) hΨa hFa hΦa hΦ₀a X _ _
    (ha₂ q μ ν X), hf₀a, LinearMap.comp_apply, LinearMap.comp_apply, ← map_sub, ← map_sub,
    add_sub_cancel_right, ← LinearMap.comp_apply t f₀, ht, LinearMap.id_apply]

end Symbols

end CoreLean.WilsonLoop
