import CoreLean.WilsonLoop.Core.FibreSymbol
import CoreLean.WilsonLoop.Core.SignedPermLabels
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Uniqueness of the fibre symbols

Supplement `S-sec:symbols`, "Symbols": the fibre of an operator at `U = 1` is "its
infinite-volume symbol".  A fibre symbol (`HasFibreSymbol`) is read only at the momenta
`2πq̃/K_m` of the tori, points of the zone `[-π, π]^d`; as the tori grow, these momenta are dense
in the zone, within `(π/K_m) √d` of every point modulo the periods `2πℤ^d`
(`exists_sub_torusMomentum_mem_cubicLattice`).  So two continuous functions of the momentum,
periodic modulo `2πℤ^d`, which agree at the momenta of the tori, agree everywhere
(`eq_of_eventually_forall_torusMomentum`), and a family of operators has at most one continuous
periodic symbol (`HasFibreSymbol.unique`).

A family `R_m` of right inverses of `T_m`, `T_m R_m = 1`, with symbols `r` and `s`, has
`s(p) r(p) = 1` at every momentum, the fibres of the composite being the composites of the fibres
when `R_m` commutes with the translations (`HasFibreSymbol.comp_eq_id`); then `s(p)` is onto at
every momentum (`HasFibreSymbol.surjective_of_comp_eq_id`).  Without the periodicity the
symbols are fixed only on the zone, and a continuous symbol may vanish far outside it.

## Main statements

* `exists_norm_sub_torusMomentum_add_le`: every point is within `(π/N) √d` of a momentum of the
  torus of side `N`, modulo the periods.
* `eq_of_eventually_forall_torusMomentum`: continuous periodic functions agreeing at the momenta
  of growing tori are equal.
* `HasFibreSymbol.unique`: a family of operators has at most one continuous periodic symbol.
* `HasFibreSymbol.comp_eq_id`, `HasFibreSymbol.surjective_of_comp_eq_id`: the symbol of a right
  inverse is a right inverse of the symbol, which is then onto.

## Implementation notes

`IsTorusSymbolOf.eqOn` (`Core/TorusSymbolUnique.lean`) and
`WeaklyContDiff.eq_of_forall_toLp_two_pi_mul_div` are the same density argument for the family of
all the tori `(ℤ/K)^d`, `K : ℕ+`; here the tori are any family whose sides tend to infinity along
a filter, such as the top lattices of a chain (`ZeroCouplingSetting.tendsto_chainScales_cellNum`),
and the symbols are read at all the labels, with no singular points.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

open Filter Representation AddAction Topology
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

open EuclideanSpace

/-- **Every point is near the momentum of a label, modulo the periods**: for a torus of side
`N ≠ 0`, every `x` is within `(π/N) √#ι` of `p_q + ℓ` for a label `q` and a period
`ℓ ∈ 2πℤ^ι` (`exists_add_mem_cubeIco`, `exists_sub_torusMomentum_mem_cubicLattice`). -/
theorem exists_norm_sub_torusMomentum_add_le {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (x : EuclideanSpace ℝ ι) :
    ∃ (q : ι → ZMod N), ∃ ℓ ∈ cubicLattice ι π,
      ‖x - (torusMomentum q + ℓ)‖ ≤ π / N * √(Fintype.card ι) := by
  have hN : (0 : ℝ) < π / N :=
    div_pos Real.pi_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N)))
  obtain ⟨g, hg, hgx⟩ := exists_add_mem_cubeIco hN x
  obtain ⟨q, hq⟩ := exists_sub_torusMomentum_mem_cubicLattice (N := N) (neg_mem hg)
  refine ⟨q, _, hq, ?_⟩
  rw [add_sub_cancel, sub_neg_eq_add, add_comm]
  exact mem_closedBall_zero_iff.1 (cube_subset_closedBall (cubeIco_subset_cube hgx))

/-- **Continuous periodic functions agreeing at the momenta of growing tori are equal**: if the
sides `K_a` of the tori tend to infinity along a nontrivial filter, and the continuous functions
`f`, `g`, periodic modulo `2πℤ^ι`, eventually agree at all the momenta `2πq̃/K_a` of the labels
of the tori, then `f = g`: every `x` is a limit of momenta of the tori modulo the periods
(`exists_norm_sub_torusMomentum_add_le`). -/
theorem eq_of_eventually_forall_torusMomentum {ι α T : Type*} [Finite ι] {l : Filter α}
    [l.NeBot] {K : α → ℕ} [∀ a, NeZero (K a)] (hK : Tendsto K l atTop) [TopologicalSpace T]
    [T2Space T] {f g : EuclideanSpace ℝ ι → T} (hf : Continuous f) (hg : Continuous g)
    (hfp : ∀ ℓ ∈ cubicLattice ι π, ∀ p, f (p + ℓ) = f p)
    (hgp : ∀ ℓ ∈ cubicLattice ι π, ∀ p, g (p + ℓ) = g p)
    (h : ∀ᶠ a in l, ∀ q : ι → ZMod (K a), f (torusMomentum q) = g (torusMomentum q)) :
    f = g := by
  have := Fintype.ofFinite ι
  funext x
  choose q ℓ hℓ hx using fun a ↦ exists_norm_sub_torusMomentum_add_le (N := K a) x
  have hy : Tendsto (fun a ↦ torusMomentum (q a) + ℓ a) l (𝓝 x) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun a ↦ (norm_sub_rev _ _).trans_le (hx a)) ?_)
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat π).comp hK).mul_const
      (√(Fintype.card ι : ℝ))
  refine tendsto_nhds_unique ((hf.tendsto x).comp hy) ?_
  refine ((hg.tendsto x).comp hy).congr' ?_
  filter_upwards [h] with a ha
  simp only [Function.comp_apply, hfp _ (hℓ a), hgp _ (hℓ a), ha]

variable {ι : Type*} {l : Filter ι} {d : ℕ} {K : ι → ℕ} [∀ m, NeZero (K m)]
  {D D' : Type*} [Finite D] [Finite D'] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {X Y : ι → Type*}
  [∀ m, AddAction (Fin d → ZMod (K m)) (X m)] [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
  {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
  {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}

omit [Finite D] [Finite D'] in
/-- **A family of operators has at most one continuous periodic symbol** (Supplement
`S-sec:symbols`, "Symbols"): two symbols agree at the momenta of the tori, and these are dense
modulo the periods as the tori grow (`eq_of_eventually_forall_torusMomentum`). -/
theorem HasFibreSymbol.unique [l.NeBot] (hK : Tendsto K l atTop)
    [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))] [T2Space ((D → V) →ₗ[ℂ] (D' → W))]
    {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)} {s s' : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)}
    (h : HasFibreSymbol l c c' T s) (h' : HasFibreSymbol l c c' T s') (hs : Continuous s)
    (hs' : Continuous s') (hsp : ∀ ℓ ∈ cubicLattice (Fin d) π, ∀ p, s (p + ℓ) = s p)
    (hsp' : ∀ ℓ ∈ cubicLattice (Fin d) π, ∀ p, s' (p + ℓ) = s' p) : s = s' :=
  eq_of_eventually_forall_torusMomentum hK hs hs' hsp hsp' <| by
    filter_upwards [h, h'] with m hm hm' q
    rw [← hm, ← hm']

open scoped LinearMap.ModuleTopology in
/-- **The symbol of a right inverse is a right inverse of the symbol**: if `T_m R_m = 1`
eventually, `R_m` commuting with the translations, and `T`, `R` have continuous periodic symbols
`s`, `r`, then `s(p) r(p) = 1` at every momentum.  The fibres of `T_m R_m` are `s r` at the
momenta of the tori (`HasFibreSymbol.comp`) and `1` (`HasFibreSymbol.id`), and the momenta are
dense modulo the periods (`eq_of_eventually_forall_torusMomentum`). -/
theorem HasFibreSymbol.comp_eq_id [l.NeBot] (hK : Tendsto K l atTop) [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W]
    [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))] [IsModuleTopology ℂ ((D → V) →ₗ[ℂ] (D' → W))]
    [TopologicalSpace ((D' → W) →ₗ[ℂ] (D → V))] [IsModuleTopology ℂ ((D' → W) →ₗ[ℂ] (D → V))]
    {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)} {R : ∀ m, (Y m → W) →ₗ[ℂ] (X m → V)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)}
    {r : EuclideanSpace ℝ (Fin d) → (D' → W) →ₗ[ℂ] (D → V)}
    (hT : HasFibreSymbol l c c' T s) (hR : HasFibreSymbol l c' c R r)
    (hRi : ∀ᶠ m in l, (translation ℂ W (Fin d → ZMod (K m)) (Y m)).IsIntertwiningMap
      (translation ℂ V (Fin d → ZMod (K m)) (X m)) (R m))
    (hTR : ∀ᶠ m in l, T m ∘ₗ R m = LinearMap.id) (hs : Continuous s) (hr : Continuous r)
    (hsp : ∀ ℓ ∈ cubicLattice (Fin d) π, ∀ p, s (p + ℓ) = s p)
    (hrp : ∀ ℓ ∈ cubicLattice (Fin d) π, ∀ p, r (p + ℓ) = r p) (p : EuclideanSpace ℝ (Fin d)) :
    s p ∘ₗ r p = LinearMap.id := by
  have := IsModuleTopology.t2Space ℂ ((D' → W) →ₗ[ℂ] (D' → W))
  refine congrFun (eq_of_eventually_forall_torusMomentum (g := fun _ ↦ LinearMap.id) hK
    (hs.linearMap_comp hr) continuous_const (fun ℓ hℓ p ↦ by simp only [hsp ℓ hℓ, hrp ℓ hℓ])
    (fun _ _ _ ↦ rfl) ?_) p
  filter_upwards [hR.comp hT hRi, hTR] with m hm hm' q
  rw [← hm q, hm', blochFibre_id]

/-- **A symbol with a right inverse symbol is onto at every momentum**
(`HasFibreSymbol.comp_eq_id`): if `T_m R_m = 1` eventually, with `R_m` commuting with the
translations, then every continuous periodic symbol `s` of `T` is onto at every `p`, given a
continuous periodic symbol of `R`. -/
theorem HasFibreSymbol.surjective_of_comp_eq_id [l.NeBot] (hK : Tendsto K l atTop)
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))] [IsModuleTopology ℂ ((D → V) →ₗ[ℂ] (D' → W))]
    [TopologicalSpace ((D' → W) →ₗ[ℂ] (D → V))] [IsModuleTopology ℂ ((D' → W) →ₗ[ℂ] (D → V))]
    {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)} {R : ∀ m, (Y m → W) →ₗ[ℂ] (X m → V)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)}
    {r : EuclideanSpace ℝ (Fin d) → (D' → W) →ₗ[ℂ] (D → V)}
    (hT : HasFibreSymbol l c c' T s) (hR : HasFibreSymbol l c' c R r)
    (hRi : ∀ᶠ m in l, (translation ℂ W (Fin d → ZMod (K m)) (Y m)).IsIntertwiningMap
      (translation ℂ V (Fin d → ZMod (K m)) (X m)) (R m))
    (hTR : ∀ᶠ m in l, T m ∘ₗ R m = LinearMap.id) (hs : Continuous s) (hr : Continuous r)
    (hsp : ∀ ℓ ∈ cubicLattice (Fin d) π, ∀ p, s (p + ℓ) = s p)
    (hrp : ∀ ℓ ∈ cubicLattice (Fin d) π, ∀ p, r (p + ℓ) = r p) (p : EuclideanSpace ℝ (Fin d)) :
    Function.Surjective (s p) := fun v ↦
  ⟨r p v, by rw [← LinearMap.comp_apply, hT.comp_eq_id hK hR hRi hTR hs hr hsp hrp p,
    LinearMap.id_apply]⟩

end CoreLean.WilsonLoop
