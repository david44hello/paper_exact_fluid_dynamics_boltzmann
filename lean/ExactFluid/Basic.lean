-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import Mathlib

@[expose] public section

namespace ExactFluid

theorem bracket_pos (v : Velocity) : 0 < bracket v := by
  unfold bracket
  positivity

end ExactFluid
