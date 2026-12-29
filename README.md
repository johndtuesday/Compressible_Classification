# Universal placement/material layout pairs for compressible anisotropic solids

**John A. Evans · University of Colorado Boulder**  
Manuscript revised December 29, 2026 · Lean 4 formalization, Stage 06

[Read the manuscript](paper/Universal_Compressible.pdf) · [Follow the proof](READER.md) · [Find a theorem](verification/index.md) · [Inspect the Lean project](lean/)

Which placements, in isotropic elasticity, and which placement-material layout pairs, in anisotropic elasticity, remain in equilibrium for every smooth stored-energy function in a given class? The placement must be affine. In the anisotropic setting, the principal stretches then determine how much freedom the material directions have.

With three distinct stretches, the layout must be uniform. If exactly two stretches agree, directions can turn from plane to plane about the simple principal axis. When all three agree, a single preferred line admits a wider family of straight fibers that preserve infinitesimal normal area. Adding a second preferred line restricts that freedom.

For a concrete example, start with the identity placement and the rotating line $u(z)=(\cos z,\sin z,0)$. The direction is constant along each fiber and changes with height. [Reinforcement.lean](lean/UniversalCompressible/Reinforcement.lean) proves nonuniformity and checks equilibrium for the single line, a perpendicular pair and an oblique pair.

## Where to start

| Manuscript | Main Lean result | What it establishes |
| --- | --- | --- |
| §4 and Table 2 | [First variation](lean/UniversalCompressible/Work.lean) | Differentiating the common energy gives the nominal stress, including the factor of two. |
| Theorem 5.2 | [Isotropic placement](lean/UniversalCompressible/Isotropic.lean#L337) | Two polynomial tests force an affine placement. Every affine placement is universal. |
| Lemmas 6.1–6.2 | [Geometry of the director](lean/UniversalCompressible/Equations.lean) | The derivative has rank at most one and each varying line is principal. |
| Theorem 6.3 | [Transverse cut](lean/UniversalCompressible/Cut.lean#L146) | The straight bundle is characterized by zero trace and determinant of its planar slope derivative. |
| Proposition 6.4 and Theorem 6.5 | [Regular chords](lean/UniversalCompressible/Chords.lean) and [full rows](lean/UniversalCompressible/FullRows.lean#L96) | The local row construction works through stationary points. [Bundle.lean](lean/UniversalCompressible/Bundle.lean#L90) connects it to three-dimensional equilibrium. |
| Theorem 6.6 | [Transverse isotropy](lean/UniversalCompressible/Classification.lean#L86) | The three stretch cases for one preferred line. |
| Theorem 7.1 | [Orthotropy](lean/UniversalCompressible/Classification.lean#L104) | In a varying frame any one of the three material axes can be fixed. |
| Theorem 8.1 | [Monoclinic symmetry](lean/UniversalCompressible/Classification.lean#L111) | The opening is constant. A varying pair turns about a common perpendicular. |
| §9.1 | [Cauchy elasticity](lean/UniversalCompressible/Cauchy.lean) | Common response functions give the same universal pairs. |

The [linked index](verification/index.md) lists 74 declarations across 29 modules. The [tab-separated map](paper-lean-map.tsv) provides the same correspondence for programmatic use.

## How many energies suffice?

[Trials.lean](lean/UniversalCompressible/Trials.lean) gives Table 4 as polynomial functions of the invariants. The counts below are sufficient. The proofs make no claim of minimality.

| Class | Tests | Declaration |
| --- | ---: | --- |
| Isotropic | 2 | [UC.isotropic_iff_two](lean/UniversalCompressible/Isotropic.lean) |
| Transversely isotropic | 4 | [UC.four_tests](lean/UniversalCompressible/Trials.lean#L144) |
| Orthotropic | 5 | [UC.five_tests](lean/UniversalCompressible/Trials.lean#L153) |
| Monoclinic with prescribed constant opening | 6 | [UC.six_tests](lean/UniversalCompressible/Trials.lean#L165) |
| Monoclinic with unknown opening | 7 | [UC.seven_tests](lean/UniversalCompressible/Trials.lean#L176) |

## Scope of the formalization

All statements are local at an interior particle. The hypotheses include smoothness, positive determinant of the placement gradient and the stated unit, orthogonality or obliquity conditions on the directions. The same energy function applies throughout the body. The conclusions concern interior force balance in the absence of body forces. Global continuation through a specimen and prescribed boundary tractions are separate problems.

The formalization uses local oriented representatives of lines, Cartesian coordinates and a transverse coordinate for the cut. It expresses a turning profile as a smooth unit vector depending on height. The [reader’s guide](READER.md) explains the equivalent formulations, the treatment of stationary points and how the nine-slot stress table specializes to each class. Lean checks the mathematical statements encoded in the source. The figures, historical discussion and physical analogies remain part of the exposition.

## Reproduce the proof checks

Use Git, [elan](https://github.com/leanprover/elan), Python 3, Make and GNU sha256sum. From the directory containing this README, run the following commands on Linux.

```sh
make manifest
(cd lean && lake exe cache get)
make lean
```

The [toolchain](lean/lean-toolchain) pins Lean 4.19.0. The [Lake manifest](lean/lake-manifest.json) pins mathlib and its dependencies. The first run needs network access to obtain them. To explore the proof in an editor, open the `lean` directory as a Lean project and start at [UniversalCompressible.lean](lean/UniversalCompressible.lean).

The last command runs `lake build` and [Audit.lean](lean/Audit.lean), then compares each declaration's dependencies with the [recorded output](verification/axioms.txt). The permitted foundations are `propext`, `Classical.choice` and `Quot.sound`. A separate source check rejects proof placeholders and extra axiom declarations. Run `make audit` to inspect the saved report without invoking Lean. The [workflow](.github/workflows/lean.yml) repeats the build and audit on GitHub.

The recorded checks used Lean 4.19.0 and locally cached mathlib modules. A separate Lake build used the same Lean sources with the dependencies supplied from that cache. Both runs produced identical axiom reports. The GitHub workflow provides a fresh test of dependency retrieval and the pinned configuration. The checksums describe this snapshot. Edits to tracked files require an updated checksum manifest.

## Manuscript, citation and attribution

The [PDF](paper/Universal_Compressible.pdf) accompanies the [TeX source](paper/Universal_Compressible.tex) and editable TikZ figures. To rebuild the paper with a standard TeX Live installation, run `latexmk -pdf Universal_Compressible.tex` from the `paper` directory. Lean and LaTeX build independently.

The unnumbered Lean formalization section of the manuscript (p. 42) describes the scope of the formal results and points to the reader's guide and theorem index. The preface describes the author's collaboration with ChatGPT. The Lean sources and recorded kernel audit are unchanged from Stage 06.

If you use this work, please cite the manuscript. When referring to a formal result, also identify the declaration and repository revision used.

The manuscript and expository materials are distributed under CC BY 4.0, and the Lean and verification code under Apache 2.0. See [LICENSE.md](LICENSE.md) for the scope of each license and [NOTICE.md](NOTICE.md) for the provenance of the adapted isotropic proof.

[Citation metadata](CITATION.cff) · [Source record and attribution](NOTICE.md) · [Licenses](LICENSE.md)
