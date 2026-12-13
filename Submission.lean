/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE.
Proves the 3SUM exponent 191979/100000 with a 14-letter alphabet and a new
transform (Submission/Boost). Based on mvp593/math at
38f05b9eeec5ea9491bd31ed9270068eb155f87e, Noah Stokes' certificate and interval
evaluator, Wang Jiong-han's weighted cache and interval tools, the ternary
construction of c0ldzy17 and floration, and work by Joshua Wharton and Hrishik
Sai Bojnal. The original benchmark is by Anthropic, based on Alman and
Vassilevska Williams.
-/
import Submission.Boost.Result

theorem Race.bound : EndStatement.ThreeSum.SolvedInTime ((191979 : Rat) / 100000) :=
  Boost.bound

#print axioms Race.bound
