import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Weakly smooth maps

A map `f : X → M` from a real normed space into a `𝕜`-module, `𝕜 = ℝ` or `ℂ`, is *weakly `C^n`*
(`WeaklyContDiff 𝕜 n f`) if every `𝕜`-linear form of `f` is `C^n`.  No norm on `M` enters, so
the notion applies to spaces of linear maps between modules which carry no norm, or a norm which
is only a scoped instance.  When `M` is finite-dimensional and normed, it is the smoothness of `f`
(`weaklyContDiff_iff_contDiff`); when `M` is finite-dimensional with its module topology, a weakly
`C^n` map is continuous, and the weakly `C^0` maps are the continuous ones
(`weaklyContDiff_zero_iff_continuous`).

The notion is meant for finite-dimensional `M`, where it asks for no norm or topology on `M`.  The
linear forms are all the algebraic ones, not only the continuous ones for some topology, so in
infinite dimensions it is much stronger than the weak smoothness of functional analysis.

The weakly `C^n` maps are closed under sums, products by `C^n` scalars, linear maps, and bilinear
maps out of a finite-dimensional space (`WeaklyContDiff.bilin`); in particular the composite of
two weakly `C^n` families of linear maps is weakly `C^n` (`WeaklyContDiff.linearMap_comp`).

## Main definitions

* `WeaklyContDiff 𝕜 n f`: every `𝕜`-linear form of `f` is `C^n` over `ℝ`.

## Main statements

* `WeaklyContDiff.add`, `.neg`, `.sub`, `.sum`, `.smul`, `.map`, `.comp_contDiff`: closure
  properties.
* `WeaklyContDiff.contDiff_bilin`, `WeaklyContDiff.bilin`, `WeaklyContDiff.linearMap_comp`: a
  bilinear map out of a finite-dimensional space takes weakly `C^n` maps to weakly `C^n` maps.
* `weaklyContDiff_iff_contDiff`: into a finite-dimensional normed space, weakly `C^n` is `C^n`.
* `WeaklyContDiff.continuous`, `weaklyContDiff_zero_iff_continuous`: into a finite-dimensional
  space with its module topology, a weakly `C^n` map is continuous, and weakly `C^0` is continuous.
-/

open scoped ContDiff

variable {𝕜 X Y M N P : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N]
  [Module 𝕜 N] [AddCommGroup P] [Module 𝕜 P] {n m : WithTop ℕ∞} {f g : X → M}

variable (𝕜 n) in
/-- **A weakly `C^n` map**: every `𝕜`-linear form of `f` is `C^n` over `ℝ`.  Into a
finite-dimensional normed space this is `ContDiff ℝ n f` (`weaklyContDiff_iff_contDiff`).

The notion is meant for finite-dimensional `M`: the forms are all the algebraic linear forms, so
in infinite dimensions it is much stronger than smoothness against the continuous linear forms. -/
def WeaklyContDiff (f : X → M) : Prop :=
  ∀ φ : M →ₗ[𝕜] 𝕜, ContDiff ℝ n fun x ↦ φ (f x)

theorem weaklyContDiff_const (c : M) : WeaklyContDiff 𝕜 n fun _ : X ↦ c :=
  fun _ ↦ contDiff_const

/-- A `C^n` scalar times a constant vector is weakly `C^n`. -/
theorem ContDiff.weaklyContDiff_smul_const {c : X → 𝕜} (hc : ContDiff ℝ n c) (v : M) :
    WeaklyContDiff 𝕜 n fun x ↦ c x • v := fun φ ↦ by
  simpa only [map_smul, smul_eq_mul] using hc.mul contDiff_const

namespace WeaklyContDiff

theorem contDiff_apply (hf : WeaklyContDiff 𝕜 n f) (φ : M →ₗ[𝕜] 𝕜) :
    ContDiff ℝ n fun x ↦ φ (f x) :=
  hf φ

theorem of_le (hf : WeaklyContDiff 𝕜 n f) (h : m ≤ n) : WeaklyContDiff 𝕜 m f :=
  fun φ ↦ (hf φ).of_le h

theorem add (hf : WeaklyContDiff 𝕜 n f) (hg : WeaklyContDiff 𝕜 n g) :
    WeaklyContDiff 𝕜 n fun x ↦ f x + g x := fun φ ↦ by
  simpa only [map_add] using (hf φ).add (hg φ)

theorem neg (hf : WeaklyContDiff 𝕜 n f) : WeaklyContDiff 𝕜 n fun x ↦ -f x := fun φ ↦ by
  simpa only [map_neg] using (hf φ).neg

theorem sub (hf : WeaklyContDiff 𝕜 n f) (hg : WeaklyContDiff 𝕜 n g) :
    WeaklyContDiff 𝕜 n fun x ↦ f x - g x := fun φ ↦ by
  simpa only [map_sub] using (hf φ).sub (hg φ)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → M} (h : ∀ i ∈ s, WeaklyContDiff 𝕜 n (f i)) :
    WeaklyContDiff 𝕜 n fun x ↦ ∑ i ∈ s, f i x := fun φ ↦ by
  simpa only [map_sum] using ContDiff.sum fun i hi ↦ h i hi φ

theorem smul {c : X → 𝕜} (hc : ContDiff ℝ n c) (hf : WeaklyContDiff 𝕜 n f) :
    WeaklyContDiff 𝕜 n fun x ↦ c x • f x := fun φ ↦ by
  simpa only [map_smul, smul_eq_mul] using hc.mul (hf φ)

theorem comp_contDiff {g : Y → X} (hf : WeaklyContDiff 𝕜 n f) (hg : ContDiff ℝ n g) :
    WeaklyContDiff 𝕜 n fun y ↦ f (g y) :=
  fun φ ↦ (hf φ).comp hg

theorem map (hf : WeaklyContDiff 𝕜 n f) (L : M →ₗ[𝕜] N) : WeaklyContDiff 𝕜 n fun x ↦ L (f x) :=
  fun φ ↦ hf (φ ∘ₗ L)

/-- A weakly `C^n` family of linear maps composed on the right with a fixed linear map. -/
theorem linearMap_comp_right {f : X → N →ₗ[𝕜] P} (hf : WeaklyContDiff 𝕜 n f) (g : M →ₗ[𝕜] N) :
    WeaklyContDiff 𝕜 n fun x ↦ f x ∘ₗ g :=
  hf.map (LinearMap.lcomp 𝕜 P g)

/-- A weakly `C^n` family of linear maps composed on the left with a fixed linear map. -/
theorem linearMap_comp_left {g : X → M →ₗ[𝕜] N} (f : N →ₗ[𝕜] P) (hg : WeaklyContDiff 𝕜 n g) :
    WeaklyContDiff 𝕜 n fun x ↦ f ∘ₗ g x :=
  hg.map (LinearMap.llcomp 𝕜 M N P f)

/-- **A bilinear form out of a finite-dimensional space takes weakly `C^n` maps to a `C^n`
function**: in a basis `(b_i)` of `M`, `B(f, g) = Σ_i b_i^*(f) B(b_i, g)`. -/
theorem contDiff_bilin [Module.Finite 𝕜 M] {g : X → N} (B : M →ₗ[𝕜] N →ₗ[𝕜] 𝕜)
    (hf : WeaklyContDiff 𝕜 n f) (hg : WeaklyContDiff 𝕜 n g) :
    ContDiff ℝ n fun x ↦ B (f x) (g x) := by
  set b := Module.finBasis 𝕜 M
  have h (x : X) : B (f x) (g x) = ∑ i, b.coord i (f x) * B (b i) (g x) := by
    conv_lhs => rw [← b.sum_repr (f x)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply]
  simp only [h]
  exact ContDiff.sum fun i _ ↦ (hf (b.coord i)).mul (hg (B (b i)))

/-- **A bilinear map out of a finite-dimensional space takes weakly `C^n` maps to a weakly `C^n`
map.** -/
theorem bilin [Module.Finite 𝕜 M] {g : X → N} (B : M →ₗ[𝕜] N →ₗ[𝕜] P)
    (hf : WeaklyContDiff 𝕜 n f) (hg : WeaklyContDiff 𝕜 n g) :
    WeaklyContDiff 𝕜 n fun x ↦ B (f x) (g x) :=
  fun φ ↦ contDiff_bilin (B.compr₂ φ) hf hg

/-- **The composite of weakly `C^n` families of linear maps is weakly `C^n`**, the outer ones
acting between finite-dimensional spaces. -/
theorem linearMap_comp [Module.Finite 𝕜 (N →ₗ[𝕜] P)] {f : X → N →ₗ[𝕜] P} {g : X → M →ₗ[𝕜] N}
    (hf : WeaklyContDiff 𝕜 n f) (hg : WeaklyContDiff 𝕜 n g) :
    WeaklyContDiff 𝕜 n fun x ↦ f x ∘ₗ g x :=
  bilin (LinearMap.llcomp 𝕜 M N P) hf hg

end WeaklyContDiff

/-- **A map into a finite product is weakly `C^n` iff its components are.** -/
theorem weaklyContDiff_pi {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module 𝕜 (M i)] {f : X → ∀ i, M i} :
    WeaklyContDiff 𝕜 n f ↔ ∀ i, WeaklyContDiff 𝕜 n fun x ↦ f x i := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun hf i ↦ hf.map (LinearMap.proj i), fun h φ ↦ ?_⟩
  have hφ (x : X) : φ (f x) = ∑ i, (φ ∘ₗ LinearMap.single 𝕜 M i) (f x i) := by
    conv_lhs => rw [← Finset.univ_sum_single (f x)]
    simp only [map_sum, LinearMap.comp_apply, LinearMap.coe_single]
  simp only [hφ]
  exact ContDiff.sum fun i _ ↦ h i _

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] {f : X → F}

/-- Into a finite-dimensional normed space, a weakly `C^n` map is `C^n`: it is the sum of its
coordinates in a basis times the basis vectors. -/
theorem WeaklyContDiff.contDiff (hf : WeaklyContDiff 𝕜 n f) : ContDiff ℝ n f := by
  set b := Module.finBasis 𝕜 F
  have h : f = fun x ↦ ∑ i, b.coord i (f x) • b i :=
    funext fun x ↦ by simpa only [Module.Basis.coord_apply] using (b.sum_repr (f x)).symm
  rw [h]
  exact ContDiff.sum fun i _ ↦ (hf (b.coord i)).smul contDiff_const

/-- A `C^n` map into a finite-dimensional normed space is weakly `C^n`: its linear forms are
continuous. -/
theorem ContDiff.weaklyContDiff (hf : ContDiff ℝ n f) : WeaklyContDiff 𝕜 n f := fun φ ↦
  ((LinearMap.toContinuousLinearMap φ).restrictScalars ℝ).contDiff.comp hf

/-- **Into a finite-dimensional normed space, weakly `C^n` is `C^n`.** -/
theorem weaklyContDiff_iff_contDiff : WeaklyContDiff 𝕜 n f ↔ ContDiff ℝ n f :=
  ⟨WeaklyContDiff.contDiff, ContDiff.weaklyContDiff⟩

end Normed

section ModuleTopology

variable [Module.Finite 𝕜 M] [TopologicalSpace M] [IsModuleTopology 𝕜 M]

/-- **A weakly `C^n` map into a finite-dimensional space is continuous**, for the module topology:
it is the sum of its coordinates in a basis, which are `C^n`, times the basis vectors. -/
theorem WeaklyContDiff.continuous (hf : WeaklyContDiff 𝕜 n f) : Continuous f := by
  have := IsModuleTopology.toContinuousAdd 𝕜 M
  set b := Module.finBasis 𝕜 M
  have h : f = fun x ↦ ∑ i, b.coord i (f x) • b i :=
    funext fun x ↦ by simpa only [Module.Basis.coord_apply] using (b.sum_repr (f x)).symm
  rw [h]
  exact continuous_finsetSum _ fun i _ ↦ (hf (b.coord i)).continuous.smul continuous_const

omit [Module.Finite 𝕜 M] in
/-- A continuous map into a space with its module topology is weakly `C^0`: its linear forms are
continuous. -/
theorem Continuous.weaklyContDiff_zero (hf : Continuous f) : WeaklyContDiff 𝕜 0 f := fun φ ↦
  contDiff_zero.2 ((IsModuleTopology.continuous_of_linearMap φ).comp hf)

/-- **Into a finite-dimensional space with its module topology, weakly `C^0` is continuous.** -/
theorem weaklyContDiff_zero_iff_continuous : WeaklyContDiff 𝕜 0 f ↔ Continuous f :=
  ⟨WeaklyContDiff.continuous, Continuous.weaklyContDiff_zero⟩

end ModuleTopology
