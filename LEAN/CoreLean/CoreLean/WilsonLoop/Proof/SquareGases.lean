module

public import CoreLean.WilsonLoop.Cluster.SigmaGas
public import CoreLean.WilsonLoop.Proof.ReferenceGas

/-!
# Reference gases with a square for each cluster

In [WL] `sec:coefficients` the weight of a cluster `Γ` on a torus is computed in the reference gas
of a square which contains the arcs of `Γ` and is long compared with its network. The square depends
on `Γ`; by `lem:locality`(i) the weight does not depend on its choice. A `TorusGasSequence` has one
gas on every torus. This file takes for it the disjoint union of the gases of all the squares
(`HardCoreGas.sigma`) and lifts each cluster to the component of its own square. No single square
has to contain all the clusters, so the bounds can be uniform in the traversal.

## Main definitions

* `TorusGasSequence.ofSquares`: the sequence of reference gases with a square for each cluster.

## Main statements

* `TorusGasSequence.torusWeight_ofSquares`: the weight of a cluster is its weight in the gas of its
  square.
* `TorusGasSequence.torusWeight_ofSquares_eq_of_equiv`: clusters whose lifts correspond, with the
  same incompatibilities and activities, have the same weight (`lem:locality`).
* `TorusGasSequence.rootBounded_of_KP_root`: the root bound `eq:root-bound`, proved at each
  traversal `b` in one gas chosen for `b`.

## Implementation notes

`TorusGasSequence.rootBounded_of_KP` sums over all the groups at `b` of the gas on `T_m`. In a
disjoint union these are the groups at `b` of every square, and this sum need not converge. In
`rootBounded_of_KP_root` the sum is over the groups at `b` of one gas, for instance that of a square
around `b`. Only the clusters at `b` of nonzero weight have to have the same weight there.

A cluster which fits in none of the squares used on `T_m` has to be lifted to `0`. The
squares therefore have to grow with `m`, so that every cluster fits in one of them on the
large tori.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:reference-gas`,
  `sec:coefficients`, `lem:locality`, `lem:root-bound`, `eq:root-bound`, `def:r-coefficients`.
-/

@[expose] public section

universe u v w

noncomputable section

namespace CoreLean.WilsonLoop

/-- The rooted sums of a cluster gas are monotone in the exponent, which has to be compared only on
the clusters at `b` of nonzero weight. -/
theorem ClusterGas.summable_and_tsum_rootNorm_mul_exp_le {K ι E : Type*} [NormedAddCommGroup E]
    (g : ClusterGas K ι E) {b : ι} {D D' : K → ℝ}
    (hD : ∀ Γ, b ∈ g.positions Γ → g.weight Γ ≠ 0 → D Γ ≤ D' Γ)
    (hs : Summable fun Γ ↦ g.rootNorm b Γ * Real.exp (D' Γ)) :
    Summable (fun Γ ↦ g.rootNorm b Γ * Real.exp (D Γ)) ∧
      ∑' Γ, g.rootNorm b Γ * Real.exp (D Γ) ≤ ∑' Γ, g.rootNorm b Γ * Real.exp (D' Γ) := by
  have hle : ∀ Γ, g.rootNorm b Γ * Real.exp (D Γ) ≤ g.rootNorm b Γ * Real.exp (D' Γ) := fun Γ ↦ by
    by_cases hb : b ∈ g.positions Γ
    · by_cases h0 : g.weight Γ = 0
      · simp [g.rootNorm_of_mem hb, h0]
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hD Γ hb h0)) (g.rootNorm_nonneg b Γ)
    · simp [g.rootNorm_of_notMem hb]
  have hs' := hs.of_nonneg_of_le
    (fun Γ ↦ mul_nonneg (g.rootNorm_nonneg b Γ) (Real.exp_pos _).le) hle
  exact ⟨hs', hs'.tsum_le_tsum hle hs⟩

namespace TorusGasSequence

variable {K : Type v} {ι : Type w}

section OfSquares

variable {Square : ℕ → Type u} (Group : ∀ m, Square m → Type u)
  (gas : ∀ m s, HardCoreGas (Group m s)) (positions : K → Finset ι) (square : ∀ m, K → Square m)
  (lift : ∀ m Γ, Multiset (Group m (square m Γ)))

/-- **The reference gases with a square for each cluster** ([WL] `sec:coefficients`): on the torus
`T_m` there are the squares `Square m`, each with its reference gas. The gas on `T_m` is the
disjoint union of these gases, and the cluster `Γ` is lifted to the gas of its square `square m Γ`.
That the square contains the arcs of `Γ` and is long compared with its network is not required
here. -/
@[simps positions]
def ofSquares : TorusGasSequence.{u} K ι where
  Group m := Σ s, Group m s
  gas m := HardCoreGas.sigma (gas m)
  positions := positions
  lift m Γ := (lift m Γ).map (Sigma.mk (square m Γ))

/-- **The weight of a cluster is its weight in the gas of its square** ([WL]
`sec:coefficients`). -/
theorem torusWeight_ofSquares (m : ℕ) (Γ : K) :
    (ofSquares Group gas positions square lift).torusWeight m Γ =
      (gas m (square m Γ)).clusterWeight (lift m Γ) :=
  HardCoreGas.clusterWeight_sigma_map (gas m) (square m Γ) (lift m Γ)

/-- **Corresponding clusters have the same weight** ([WL] `lem:locality`): let `f` map the groups of
the square of `Γ` to those of the square of `Γ'` and carry the lift of `Γ` to that of `Γ'`. If `f`
is injective on the lift of `Γ` and preserves there the incompatibility and the activities, then `Γ`
and `Γ'` have the same weight on `T_m`. The properties of `f` are assumed here (expected from
`lem:locality`(ii) for a translation by the period, and from `lem:locality`(i) for two squares which
contain the same arcs). -/
theorem torusWeight_ofSquares_eq_of_equiv {m : ℕ} {Γ Γ' : K}
    (f : Group m (square m Γ) → Group m (square m Γ')) (hf : Set.InjOn f {q | q ∈ lift m Γ})
    (hi : ∀ q ∈ lift m Γ, ∀ r ∈ lift m Γ, (gas m (square m Γ')).Incompatible (f q) (f r) ↔
      (gas m (square m Γ)).Incompatible q r)
    (ha : ∀ q ∈ lift m Γ, (gas m (square m Γ')).activity (f q) = (gas m (square m Γ)).activity q)
    (hl : lift m Γ' = (lift m Γ).map f) :
    (ofSquares Group gas positions square lift).torusWeight m Γ' =
      (ofSquares Group gas positions square lift).torusWeight m Γ := by
  rw [torusWeight_ofSquares, torusWeight_ofSquares, hl]
  exact (gas m (square m Γ)).clusterWeight_map (gas m (square m Γ')) f hf hi ha

end OfSquares

/-- **The root bound, root by root** ([WL] `lem:root-bound`, second bound of `eq:root-bound`): for
every torus `T_m` and every traversal `b` let `G m b` be a gas, for instance that of a square around
`b`, in which the clusters at `b` are read by `read m b`, and let `rooted m b` be its groups at `b`.
Assume that
* `G m b` satisfies the condition of Kotecký and Preiss for `h̄e^d` and `a` with `|c| ≤ h̄`, and
  `Σ_{𝒢 ∈ rooted m b} h̄(𝒢) e^{a(𝒢) + d(𝒢)} ≤ C` (expected from the first bound of `eq:root-bound`);
* every cluster `Γ` at `b` of nonzero weight on `T_m` has the same weight in `G m b` (expected from
  `lem:locality`(i) on the one torus `T_m`), has there a group at `b`, and is determined by its
  reading;
* `D(Γ)` is at most the sum of `d` over the reading of such a `Γ`.

Then the root bound `C` with the weight `e^D` holds on every torus. -/
theorem rootBounded_of_KP_root (S : TorusGasSequence.{u} K ι) {Q : ℕ → ι → Type*}
    (G : ∀ m b, HardCoreGas (Q m b)) (rooted : ∀ m b, Set (Q m b))
    (read : ∀ m b, K → Multiset (Q m b)) {hbar d a : ∀ m b, Q m b → ℝ} {D : K → ℝ} {C : ℝ}
    (hc : ∀ m b q, ‖(G m b).activity q‖ ≤ hbar m b q)
    (hKP : ∀ m b, (G m b).KP (fun q ↦ hbar m b q * Real.exp (d m b q)) (a m b))
    (hN : ∀ m b, Summable fun q : rooted m b ↦ hbar m b q * Real.exp (a m b q + d m b q))
    (hC : ∀ m b, ∑' q : rooted m b, hbar m b q * Real.exp (a m b q + d m b q) ≤ C)
    (hw : ∀ m b Γ, b ∈ S.positions Γ → S.torusWeight m Γ ≠ 0 →
      S.torusWeight m Γ = (G m b).clusterWeight (read m b Γ))
    (hpos : ∀ m b Γ, b ∈ S.positions Γ → S.torusWeight m Γ ≠ 0 → ∃ q ∈ read m b Γ, q ∈ rooted m b)
    (hinj : ∀ m b, Set.InjOn (read m b) {Γ | b ∈ S.positions Γ ∧ S.torusWeight m Γ ≠ 0})
    (hD : ∀ m b Γ, b ∈ S.positions Γ → S.torusWeight m Γ ≠ 0 →
      D Γ ≤ ((read m b Γ).map (d m b)).sum) :
    S.RootBounded D C := by
  classical
  intro m b
  -- the groups at `b` are those with the one position `()`
  let J : Q m b → Finset Unit := fun q ↦ if q ∈ rooted m b then {()} else ∅
  have hJ : {q | () ∈ J q} = rooted m b := by ext q; by_cases h : q ∈ rooted m b <;> simp [J, h]
  have hN' : Summable fun q : {q | () ∈ J q} ↦ hbar m b q * Real.exp (a m b q + d m b q) := by
    rw [hJ]; exact hN m b
  have hC' : ∑' q : {q | () ∈ J q}, hbar m b q * Real.exp (a m b q + d m b q) ≤ C := by
    rw [hJ]; exact hC m b
  have hcomp := ClusterGas.summable_and_tsum_rootNorm_mul_le_of_comp (S.torusGas m)
    ((G m b).toClusterGas J) (read m b) (fun _ ↦ ()) (b := b) (fun Γ' ↦ (Γ'.map (d m b)).sum)
    (hw m b)
    (fun Γ hb h0 ↦ (G m b).mem_toClusterGas_positions.2 <|
      (hpos m b Γ hb h0).imp fun q hq ↦ ⟨hq.1, by simp [J, hq.2]⟩)
    (fun _ _ h₁ h₁' h₂ h₂' h ↦ hinj m b ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ h)
    ((G m b).summable_rootNorm_mul_exp_toClusterGas (hc m b) (hKP m b) hN')
  have hle := (S.torusGas m).summable_and_tsum_rootNorm_mul_exp_le (hD m b) hcomp.1
  exact ⟨hle.1, hle.2.trans <| hcomp.2.trans <|
    ((G m b).tsum_rootNorm_mul_exp_toClusterGas_le (hc m b) (hKP m b) hN').trans hC'⟩

end TorusGasSequence

end CoreLean.WilsonLoop
