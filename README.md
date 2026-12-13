# Deterministic integer 3SUM in O(n^1.91979)

The Lean theorem `Race.bound` in [Submission.lean](Submission.lean) proves the
Big O Speedrun word-RAM bound for 3SUM with exponent

```text
191979/100000 = 1.91979
```

The conclusion is `EndStatement.ThreeSum.SolvedInTime` from the unchanged
[benchmark statement](https://github.com/anthropics/formal-math/blob/e1a4e6508154ea59f030480661590a9fe3018011/3sum-apsp/EndStatement.lean).
`Submission/EndStatement.lean` is a byte-for-byte copy of it
(SHA-256 `4291e3f05781cea42f9d672ff73ceac1f6d1a0c3021038e94372fa8f7e1ad987`).
[Big O Speedrun leaderboard](https://bigospeedrun.com/3sum)

## What changed

This proof starts from Max Petersen's Lean Verified proof at
[mvp593/math@38f05b9](https://github.com/mvp593/math/tree/38f05b9eeec5ea9491bd31ed9270068eb155f87e)
(exponent 1.920279408184742288378697551909589123). It keeps the overall
reduction of that proof. The indices are split into three roles, carries are
handled by trying all carry sequences, and a linear hash is built one row at
a time while a potential over paired minors decreases. Colliding endpoints
are then removed, and the remaining candidates are tested with moments. The
Lean modules for several of these steps are reused unchanged from
`Submission/ThreeSum`: `Greedy`, `FiniteMomentZeroDetector`,
`TernaryCarryCode`, `TernaryCoverHashes`, `TernaryExtensionSeedSemantics`,
`TernaryPairedTensor` and `TernarySignedLayout`, together with the modules
they import.

Two parts are new.

**Alphabet.** The ternary digits are replaced by a 14-letter alphabet in Z².
With x = (1, 0), y = (1, 1) and z = (1, 2), and products written for sums in
Z², the letters are

```text
1, x, y, z, x², xy, xz, yz, z², x²y, x²z, xyz, xz², yz²
```

that is, all pairs (k, j) with 0 ≤ k ≤ 3 and 0 ≤ j ≤ 2k except (3, 0) and
(3, 6). Letters are added coordinatewise, and v ⪯ w means that w − v is a
letter. In the order above, the output profile is

```text
π = (56422, 10695, 10733, 10695, 1863, 2015, 1997, 2015, 1863, 329, 347, 350, 347, 329) / 100000
c = (0, 1736, 1732, 1736, 3500, 3478, 3530, 3478, 3500, 5311, 5317, 5309, 5317, 5311) / 1000
```

with letter costs c, query multiplier r = 1.52 and cache cutoff T = 0.92638.
The local covers of the previous proof are generalized to this alphabet, with
the injective label ℓ(k, j) = 16k + j.

**Transform.** The convolution over words in Σ^q is computed with a new
one-letter transform. It consists of integer matrices M = U + t⁴V (forward)
and N = J + t⁴K (backward), supported on pairs v ⪯ w. Put
h(x^i y^j z^k) = 3i + j + 3k. For all letters a, b and c, the Laurent
polynomial t^(h(a)+h(b)−h(c)) Σ_w N_cw M_wa M_wb has no negative powers of t,
and its constant term is 2 if a + b = c and 0 otherwise. Lean checks this for
all 14³ triples. Applied coordinatewise to words, the constant term divided by
2^q is exactly the convolution. As in the weighted cache, every stage caches
all words of cost at most qT and completes each request on its own down-set.
This gives the bank rate B = T + log Σ_v e^(−c_v) and the query rate
Q = −rT + Σ_w π_w log Σ_{v ⪯ w} e^(r c_v).

With H the output entropy, A the input entropy, D the mean log number of
ordered splits and R = (H + D)/2, the running-time exponent is
max{1, 2A/H, 2B/H, 2 + (2Q − D)/H, 2 − D/H}, which this profile keeps below
1.91979. The algorithm, its correctness, the transform, the covers, the
exponent calculation and the compilation to the word RAM are all proved in
Lean.

## Files

The new modules are in [Submission/Boost](Submission/Boost).

- [Result](Submission/Boost/Result.lean) combines the parts. Start with
  [Block](Submission/Boost/Block.lean) for the finite interfaces `Cover`
  and `Kernel`, [Cone](Submission/Boost/Cone.lean) for the profile, and
  [Schedule](Submission/Boost/Schedule.lean) for the exponent calculation.
- The `Cover*` modules build the covers from fixed types, hash projections
  and trimming. The `Deform*` modules contain the transform data, the
  interpolation identity and the two cost estimates of the transform. The
  `Tensor*` modules evaluate batches of requests using shared and
  request-specific cache entries.
- The `Pair*`, `Menu*` and `Search*` modules implement and justify the
  deterministic choice of hash rows. `Raw*`, `Slots` and `Collect` turn
  batches of weighted records into convolution requests. `Score*` computes
  the potential, `Prune*` checks the discarded endpoints, and `Detect*` tests
  the cleaned supports. `Lift*` gives the reduction from signed integers with
  distinct positions.
- [Machine](Submission/Boost/Machine.lean) defines the algorithm calculus,
  and [Compiler](Submission/Boost/Compiler.lean) proves the bridge to
  `EndStatement`, including the simulation for every sufficiently large word
  width.

`Submission/ThreeSum`, `Submission/ThreeSumApsp` and
`Submission/EndStatement.lean` are unchanged from mvp593/math@38f05b9.
Inherited files that this proof does not use (`Submission/Weighted`,
`Submission/Optimality` and `Submission/PaperStatements.lean`) are omitted.

## Build

Use the pinned toolchain `leanprover/lean4:v4.33.1` and the pinned Mathlib
(`0df444a360eaa60ab8c11dca51a86af692955474`). From this directory:

```sh
lake exe cache get
lake build
lake env lean Submission.lean
```

The last command replays the entry point. Lean reports that `Race.bound`
depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Source credit

Author of this version: [Tao He](https://github.com/HtBest).

This proof builds on Max Petersen's proof at mvp593/math@38f05b9 (verifier
issue 347). That proof uses the certificate and the kernel-checked logarithm
interval evaluator of Noah Stokes
([noah-stokes/3sum-improved-bound@ca44739](https://github.com/noah-stokes/3sum-improved-bound/tree/ca44739cbd0950b0a5d05ed8ceee35f23902052f),
verifier issue 340). It also builds on Max Petersen's earlier proofs, on Wang
Jiong-han's weighted cache and interval tools, on c0ldzy17's ternary
construction with floration's refinements, and on numerical certificates and
parameter refinements by Joshua Wharton and Hrishik Sai Bojnal. The role
separation, carry handling, paired-minor hashing, collision cleanup, moment
detector and cached transform of this proof come from that line of work.
Anthropic formalized the word-RAM benchmark, based on the work of Josh Alman
and Virginia Vassilevska Williams.

## License

Apache-2.0, as for the upstream proof. See [LICENSE](LICENSE) and
[NOTICE](NOTICE). Files added in this version carry the line
"Copyright (c) 2026 Tao He". The third-party notes below are copied unchanged
from the upstream README and describe the inherited sources.

<details>
<summary>Third-party attribution and license text</summary>

```text
Inherited source and license provenance
======================================

The license text below is copied from benchmark/LICENSE in the
verified source project. It accompanies the inherited sources bearing
the original Apache-2.0 copyright/license notices. Those notices have
been preserved byte-for-byte. In the inherited benchmark files, staging
changes only local import paths. Additional ThreeSum proof modules also
contain compatibility edits for the verifier's pinned Lean version.

The inherited benchmark sources are EndStatement.lean,
PaperStatements.lean, and the ThreeSumApsp/ directory, now beneath
Submission/. Their recorded upstream is the 3sum-apsp source tree
vendored by qawbecrdtey/ImprovedExponents at commit
0725f2477587d67212936777b8a264c9793ac7bb. Original Anthropic, PBC
copyright notices and source credits are retained.

This staging notice does not assign a new author, copyright owner,
or license to any additional project source.

Changes for the 1.920279408184742288378697551909589123 bound
=================================================
Submission.lean exports the refined Race.bound. The following inherited
files were modified to tighten the weighted runtime estimates and margins.
The ternary profile counts (on the 300000000000000000 grid), the cut slope,
and the Gibbs roots were retuned at fixed digit costs 1369/2740, all
logarithm interval bounds in Parameters.lean were regenerated at a
$10^{-36}$ grid, the slack-chain unit was shrunk to $2\times10^{-36}$ by
raising the profile threshold to $K\ge10^{37}$, and the derived schedule
numerals were updated accordingly:

  Submission/Weighted/Parameters.lean
  Submission/Weighted/GlobalParameters.lean
  Submission/Weighted/GlobalLocalParameters.lean
  Submission/Weighted/Schedule.lean
  Submission/Weighted/Global/DimensionBounds.lean
  Submission/Weighted/Global/LightTernaryPrefixSetup.lean
  Submission/Weighted/Global/TernaryActualColoredRuntime.lean
  Submission/Weighted/Global/TernaryActualPrefixRuntime.lean
  Submission/Weighted/Global/TernaryActualSeedRuntime.lean
  Submission/Weighted/Global/TernaryArenaCountReady.lean
  Submission/Weighted/Global/TernaryArenaPrefixFootprints.lean
  Submission/Weighted/Global/TernaryArenaPrefixPrepareAllocation.lean
  Submission/Weighted/Global/TernaryCoverCapParameters.lean
  Submission/Weighted/Global/TernaryCoverFrequency.lean
  Submission/Weighted/Global/TernaryCoverScale.lean
  Submission/Weighted/Global/TernaryEntropyRates.lean
  Submission/Weighted/Global/TernaryGoodOutputCatalog.lean
  Submission/Weighted/Global/TernaryOversizeOverhead.lean
  Submission/Weighted/Global/TernaryOversizePrime.lean
  Submission/Weighted/Global/TernaryOversizeRates.lean
  Submission/Weighted/Global/TernaryPartitionCount.lean
  Submission/Weighted/Global/TernaryPrefixSetupResources.lean
  Submission/Weighted/Global/CountFrontendBudget.lean
  Submission/Weighted/Global/TernaryConcreteProfile.lean
  Submission/Weighted/Global/TernaryActualRuntimeParameters.lean
  Submission/Weighted/Global/TernaryArenaFixedParameters.lean
  Submission/Weighted/Global/TernaryPairedCollisionRate.lean
  Submission/Weighted/Global/TernaryPairedFamilyMargin.lean
  Submission/Weighted/Global/TernarySignedParameters.lean

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
```

</details>
