/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE.
Proves the 3SUM exponent
5910643642189701387655904663837742746551/3249410257927940024502834842568520812309
(about 1.81898965). The algorithm reduces integer 3SUM to counting over a
finite abelian group (Submission/Offset, Submission/Joint) and evaluates the
counts with a compressed tensor product whose asymptotic rank is bounded
geometrically: signed nested subgroup boxes with zero direct width
(Submission/Shell), seven-position sites with biased source counts
(Submission/Phase, Submission/Tilt), a color prefix (Submission/Paint), and a
strengthened variance test for the placement (Submission/Chord,
Submission/Curve). The method builds on Section 6 of Yilin Liu,
"Deterministic Algorithms for 3SUM and Min-Plus Convolution over the Reals",
hexagon:2612.02029v1, and the variance bound in Appendix B of Liu's
hexagon:2612.01673v1; no result of these manuscripts is assumed. The
geometric rank bounds and the matrix multiplication bound come from OpenAI's
Lean development (openai/math, adapted in Submission/OAI; Apache-2.0, see
Submission/OAI/LICENSE). The RAM compiler, signed-digit lift and row search
(Submission/Boost) are from the earlier version of this repository, which builds
on mvp593/math at 38f05b9eeec5ea9491bd31ed9270068eb155f87e. The original
benchmark is by Anthropic, based on Alman and Vassilevska Williams.
-/
import Submission.Curve.Places
import Submission.Paint.Parameters

theorem Race.bound : EndStatement.ThreeSum.SolvedInTime ((5910643642189701387655904663837742746551 : Rat) / 3249410257927940024502834842568520812309) :=
  Boost.Paint.paid Boost.Curve.placed

#print axioms Race.bound
