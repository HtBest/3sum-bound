/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Pillar
import Submission.Chord.Park
import Submission.Chord.Highway0
import Submission.Chord.Highway1
import Submission.Chord.Highway2
import Submission.Chord.Highway3
import Submission.Chord.Highway4
import Submission.Chord.Highway5
import Submission.Chord.Highway6
import Submission.Chord.Highway7

namespace Boost.Chord.Mirror

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem round (ok : RangePaid dims anchor lowFit ⟨96080442,104830442,11566080,14066080⟩) : Paid dims ⟨96080442,104830442,11566080,14066080⟩ := by
  intro x y z hx hy hz hc
  right
  have cert := park (o := anchor) (v := lowFit) (a := 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (b := 14285710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    dims_sound (by decide) (by decide) highway0 highway1 highway2 highway3 highway4 highway5 highway6 highway7
    (x/z) (y/z) (div_pos hx hz) (div_pos hy hz)
  have cmp : |x/z-units anchor.a| ≤ signedUnits 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ∧ |y/z-units anchor.b| ≤ signedUnits 14285710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    have hor : (hull (atCoord 96080442) (atCoord 104830442)).mem (x/z) :=
      (coord_mem _).between (coord_mem _) hc.1 hc.2.1
    have vert : (hull (atCoord 11566080) (atCoord 14066080)).mem (y/z) :=
      (coord_mem _).between (coord_mem _) hc.2.2.1 hc.2.2.2
    have m := hor.sub (units_mem anchor.a)
    have n := vert.sub (units_mem anchor.b)
    have ra := signedUnits_mem 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    have rb := signedUnits_mem 14285710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    rw [abs_le,abs_le]
    exact ⟨⟨(neg_mem ra).le m (by decide +kernel),m.le ra (by decide +kernel)⟩,
      ⟨(neg_mem rb).le n (by decide +kernel),n.le rb (by decide +kernel)⟩⟩
  obtain ⟨p,hp,hr⟩ := ok _ _ hc
  exact ⟨p,(cert cmp.1 cmp.2).trans hp,hr⟩

end Boost.Chord.Mirror
