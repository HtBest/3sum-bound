# Deterministic integer 3SUM in O(n^1.81898965…)

The Lean theorem `Race.bound` in [Submission.lean](Submission.lean) proves the
Big O Speedrun word-RAM bound for 3SUM with exponent

```text
5910643642189701387655904663837742746551/3249410257927940024502834842568520812309
= 1.8189896544361736109174836768949809001…
```

The conclusion is `EndStatement.ThreeSum.SolvedInTime` from the unchanged
[benchmark statement](https://github.com/anthropics/formal-math/blob/e1a4e6508154ea59f030480661590a9fe3018011/3sum-apsp/EndStatement.lean).
`Submission/EndStatement.lean` is a byte-for-byte copy of it
(SHA-256 `4291e3f05781cea42f9d672ff73ceac1f6d1a0c3021038e94372fa8f7e1ad987`).
[Big O Speedrun leaderboard](https://bigospeedrun.com/3sum)

The previous version of this repository, commit
[9b0d229](https://github.com/HtBest/3sum-bound/tree/9b0d229f6eacd1619711d93566b55174b3b48526)
(exponent 191979/100000, verifier issue 357), used a 14-letter alphabet in the
weighted-cache framework. This version uses a different construction. The
parts of the earlier proof that it still uses are listed below.

## The construction

The algorithm reduces integer 3SUM to counting over a finite abelian group and
evaluates the counts with a compressed tensor product whose asymptotic rank is
bounded geometrically. It builds on the framework of Section 6 of Yilin Liu,
[*Deterministic Algorithms for 3SUM and Min-Plus Convolution over the Reals*](https://hexagonmath.org/pdf/2612.02029v1)
(hexagon:2612.02029v1): sites whose positions are permuted by translations
depending on a tag, the site counts as a shared label, a fixed local table
placed at a fourth point together with the variance test that certifies this
placement (which that paper takes from Appendix B of Liu's
*Min-plus products via sparse modular listing*, hexagon:2612.01673v1), and
the correction step with offset dictionaries. Liu obtains the deterministic
exponent 1.8340 for 3SUM over the reals. The following changes bring the
exponent of the framework to 1.81899 in the integer word-RAM model.

- **Signed nested subgroup boxes.** There is no direct index for displacements.
  The construction takes a flag of nested label subgroups and a signed
  combination of indicator functions of product boxes whose value at zero is
  one and whose weighted mass at nonzero displacements is small, so that the
  sparse displacements cancel in the sum. `Submission/Shell` builds the
  action (`Make.lean`), chooses the flags to limit the number of live terms
  (`Mass.lean`) and proves the signed recovery identity, including the
  subtraction of off-diagonal terms (`Recover.lean`).
- **Zero direct width.** All position coordinates enter the interpolation.
  Cosets serve only as slot labels on the output side, and the right input
  carries no copy of the characters (`Shell/Gate.lean`). This step lowers the
  exponent from about 1.834 to about 1.824.
- **Color prefix and seven-position sites.** A prefix of the color is
  interpolated together with the positions. Both sides are forced to agree on
  the prefix by one affine shift, chosen row by row by conditional
  expectations, and inputs that coincide are counted separately. The prefix
  filters the tests of the correction step (`Paint/Oracle.lean`,
  `Sweep.lean`, `Visit.lean`). Each site has seven positions, and the source
  positions of a site form an image of {0}, {0,1}, {0,1,3} or {0,1,2,4} under
  the affine group of F_7.
- **Biased source counts.** The number of source bits at a site may follow a
  law other than the binomial one, at a Kullback–Leibler cost, and only orbits
  whose total histogram is close to the target law are kept
  (`Submission/Phase`, `Submission/Tilt`).
- **Strengthened variance test.** Adding the point of minimal variance to the
  three placed points and bounding spectral prices from below by a mean width
  gives a strict margin in the placement test. Tilted chords, a deficit budget
  shared by three chords and a dual-simplex bound turn this margin into the
  final rates (`Submission/Chord`). The mean-width bound follows OpenAI's
  paper cited below. Liu's Appendix E pursues the same kind of strengthening,
  with the same ideal radii but different estimates.

The rest of the proof is as follows. The inputs are written in a signed radix
and mapped by linear hashes into vector spaces over a large prime field, and
pairs of indices are labelled by points of finite charts
(`Submission/Offset`). Leftover hashing of the site counts gives surjections
on many tags at once (`Submission/Lock`). `Submission/Curve` places the left
input, the right input, the output and the local table in a CAT(0) space,
bounds the rational asymptotic rank of the dense tensor (`Rank.lean`), and
pads and evaluates large tensor powers with exact integer scaling
(`Power.lean`). `Paint/Price.lean` collects the rank and cost conditions,
`Paint/Parameters.lean` assembles the proof, and `Submission/Joint` lifts the
counting procedure to the word RAM (`Joint/Final.lean`). The directories
`Band`, `Turn`, `Pocket`, `Mid`, `Strip`, `Trade` and `Wheel` contain
supporting lemmas. All rates are exact integer literals in the Lean files, and
the Lean proof does not assume any earlier 3SUM exponent or any result of the
manuscripts cited here.

## The exact infimum for this method

Let α* = 2 − u* = 1.8189896544361736109174836768949809001…, where u* is a
coordinate of the unique solution, in an explicit box, of a saddle-point
system in 26 real unknowns for the rates of this construction. We have proved
that the construction gives every exponent α > α*, and that no choice of its
real parameters gives an exponent at or below α*. These parameters include the
site frequencies, the source-count laws, the rates, the placement masses and
the chord plans. So α* is the exact infimum of the exponents this method can
prove. The fraction above is the smallest reduced fraction above α* whose
numerator and denominator have at most 40 decimal digits, which is the
tightest bound the method can give under the leaderboard's 40-digit rule. The
infimum is a statement about this rate calculation, not a lower bound for
3SUM. Its proof uses computer-checked numerical certificates and is not part
of the Lean development.

## Results from OpenAI's Lean development

The geometric rank bounds use OpenAI's formalization of
[*Euclidean geometry in the asymptotic spectrum of tensors*](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026)
(OpenAI, November 24, 2026), including its CAT(0) comparison. Rectangular
matrix products use the upper bound on the exponent of matrix multiplication
at shapes (AB, AC, BC). In the analysis this is the rectangular bound of
Uznański (Theorem 1.1 of [arXiv:2610.10494](https://arxiv.org/abs/2610.10494)),
and in Lean it is proved from OpenAI's development of
[*The matrix multiplication exponent is nine fourths*](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026)
(OpenAI, November 24, 2026). These sources are in `Submission/OAI`, adapted
from
[openai/math@0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI).
The bounds are proved, not assumed.

## Files

| Directory | Files | Origin |
|---|---|---|
| `Submission/Offset`, `Joint`, `Shell`, `Lock`, `Phase`, `Paint`, `Chord`, `Curve`, `Tilt`, `Band`, `Turn`, `Pocket`, `Mid`, `Strip`, `Trade`, `Wheel`, and `Submission/MMBilinear.lean` | 369 | New in this version |
| `Submission/OAI` | 403 Lean files and `LICENSE` | From openai/math@0a7d702 (`lean/OAI/LinearAlgebra`, `lean/OAI/Geometry`, `lean/OAI/Probability`). 42 files are unchanged. 232 files differ only in their import paths, and their first line says so. The other 129 were also changed for Lean 4.33.1 and this proof, and their first line says so. |
| `Submission/Boost` | 69 | Unchanged from the previous version of this repository: the algorithm calculus and its compiler to the word RAM (`Machine`, `Compiler`, `Comp*`), the signed-digit lift (`Lift*`, `Radix*`, `Digits*`), the deterministic row search with the paired-minor potential (`Pair*`, `Menu*`, `Search*`, `Score*`, `Prune*`), and supporting tensor and detection modules |
| `Submission/ThreeSum` | 78 | Unchanged from mvp593/math@38f05b9 |
| `Submission/ThreeSumApsp`, `Submission/EndStatement.lean` | 18 | Anthropic's benchmark sources, unchanged from mvp593/math@38f05b9 |

The 38 modules of the previous version that this proof does not use were
removed, among them the 14-letter alphabet and its transform.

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

Author of this version: [Tao He](https://tao-he.com).

The method builds on Section 6 of Yilin Liu's manuscript hexagon:2612.02029v1
and on the variance bound in Appendix B of Liu's hexagon:2612.01673v1, as
described above. The geometric rank bounds and the matrix multiplication
bound are proved with OpenAI's openai/math Lean development, which is
licensed under Apache-2.0; its license is included at
[Submission/OAI/LICENSE](Submission/OAI/LICENSE). The rectangular matrix
multiplication bound is due to Przemysław Uznański (arXiv:2610.10494).

The word-RAM compiler, the signed-digit lift and the row search come from the
previous version of this repository. That version builds on Max Petersen's
proof at mvp593/math@38f05b9 (verifier issue 347), and through it on the
certificate and logarithm interval evaluator of Noah Stokes (verifier issue
340), Wang Jiong-han's weighted cache and interval tools, c0ldzy17's ternary
construction with floration's refinements, and numerical certificates and
parameter refinements by Joshua Wharton and Hrishik Sai Bojnal. The
`Submission/ThreeSum` modules used here, including the paired-minor tensor,
the moment detector and the carry code, are from that line of work.
Anthropic formalized the word-RAM benchmark, based on the work of Josh Alman
and Virginia Vassilevska Williams.

## License

Apache-2.0, as for the upstream proofs. See [LICENSE](LICENSE) and
[NOTICE](NOTICE). Files added by Tao He carry the line
"Copyright (c) 2026 Tao He". The third-party notes below are copied unchanged
from the README of mvp593/math@38f05b9 and describe the inherited sources.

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
