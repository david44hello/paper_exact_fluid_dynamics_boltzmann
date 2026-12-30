-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.LocalBranches

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Branches
open ModeEnergy

/-- The physical generator is obtained on the imaginary axis of the
complex parameter. This avoids choosing angular sectors or labeling
crossing branches by their order on the real axis. -/
def parameter (r : ℝ) := -Complex.I * (r : ℂ)

theorem norm_parameter (r : ℝ) : ‖parameter r‖ = |r| := by simp [parameter]

theorem real_analytic {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℝ (fun r => -(f (parameter r)).re) 0 := by
  have hp : AnalyticAt ℝ parameter 0 :=
    analyticAt_const.mul (Complex.ofRealCLM.analyticAt _)
  have hh : AnalyticAt ℝ f (parameter 0) := by
    rw [show parameter 0 = 0 by simp [parameter]]
    exact hf.restrictScalars
  exact ((Complex.reCLM.analyticAt _).comp (hh.comp hp)).neg

end Branches

end ExactFluid
end
