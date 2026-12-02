module

public import KrzyzUniformBound.ChallengeDefs

/-!
# Shared Definitions and Basic Periodicity for the Uniform Krzyż Bound

Re-exports the core definitions from `KrzyzUniformBound.ChallengeDefs` and proves
`2π`-periodicity of `atomicPhase`.
-/

set_option autoImplicit false

@[expose] public section

namespace KrzyzUniformBound

/-- `atomicPhase cfg` is `2π`-periodic. -/
lemma atomicPhase_periodic (cfg : AtomicConfig) :
    Function.Periodic (atomicPhase cfg) (2 * Real.pi) := by
  intro θ
  unfold atomicPhase
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have harg : (θ + 2 * Real.pi - cfg.angle j) / 2 = (θ - cfg.angle j) / 2 + Real.pi := by ring
  rw [harg, Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq]

end KrzyzUniformBound
