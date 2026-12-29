# From the manuscript to Lean

Each link opens the declaration at its source line on GitHub. All names start with `UC.`. The paper number locates the argument and the last column describes the step proved in Lean. The [reader’s guide](../READER.md) explains how the definitions fit together.

[Manuscript](../paper/Universal_Compressible.pdf) · [Tabular index](../paper-lean-map.tsv) · [Axiom report](axioms.txt)

## From energy to equilibrium

| Paper | Declaration | Mathematical step |
| --- | --- | --- |
| §4, Table 2 | [UC.Variation.table2](../lean/UniversalCompressible/Variation.lean#L106) | Differentiate all nine invariant entries with the material directions fixed |
| Eq. (4.3) | [UC.Variation.nominal_work](../lean/UniversalCompressible/Work.lean#L71) | The first variation is twice the contraction of the stored stress with the increment |
| Eq. (4.2) | [UC.div_outer](../lean/UniversalCompressible/Stress.lean#L90) | Divergence of a dyad by differentiating its columns |
| Eq. (4.4) | [UC.div_scale](../lean/UniversalCompressible/Stress.lean#L55) | Scalar product rule |
| §6.3 | [UC.div_wt](../lean/UniversalCompressible/Stress.lean#L106) | Strain-weighted divergence |
| §§6.2, 7.2, 8.2 | [UC.volume_reduction](../lean/UniversalCompressible/Energies.lean#L137) | All smooth common energies and the volume-pair tests on an affine chart |
| §§5–8 | [UC.placement_of_universal](../lean/UniversalCompressible/Material.lean#L133) | Every anisotropic class contains the two placement tests |
| Eqs. (6.2), (7.1), (8.1) | [UC.universal_equations](../lean/UniversalCompressible/Equations.lean#L15) | Equivalence on the original placement before affine reduction |
| Lemma 6.1 | [UC.rank_one](../lean/UniversalCompressible/Equations.lean#L70) | The nonzero derivative has an explicit perpendicular dyad form |
| Lemma 6.2 | [UC.principal_at_regular](../lean/UniversalCompressible/Equations.lean#L106) | Principal alignment from the one-line equations |
| Eqs. (6.3), (7.2), (8.2) | [UC.universal_reduction](../lean/UniversalCompressible/Reduction.lean#L61) | Equivalence to affineness and the reduced table |

## Isotropy and the two placement tests

| Paper | Declaration | Mathematical step |
| --- | --- | --- |
| §5.2, pp. 13–14 | [UC.trialStress](../lean/UniversalCompressible/Isotropic.lean#L306) | Derivatives of both polynomial tests |
| §5.2 | [UC.hessianZero](../lean/UniversalCompressible/Isotropic.lean#L179) | Harmonic placement and constant intensity imply zero Hessian |
| Theorem 5.2 | [UC.isotropic_iff_affine](../lean/UniversalCompressible/Isotropic.lean#L337) | Equivalence at the marked particle |
| Theorem 5.2 | [UC.isotropic_iff_two](../lean/UniversalCompressible/Isotropic.lean#L345) | Two tests suffice |

## One preferred line

| Paper | Declaration | Mathematical step |
| --- | --- | --- |
| Lemma 6.1 | [UC.dyad_iff](../lean/UniversalCompressible/Geometry.lean#L115) | Unit dyad equation in product-rule form |
| Lemma 6.1 | [UC.trace_square](../lean/UniversalCompressible/Geometry.lean#L128) | Trace of the squared derivative vanishes |
| Lemma 6.1 | [UC.square_zero](../lean/UniversalCompressible/Algebra.lean#L92) | Nilpotence of the spatial derivative |
| Lemma 6.2 and §6.7 | [UC.coupled](../lean/UniversalCompressible/Algebra.lean#L125) | Recover principal alignment at regular points from the mixed test |
| §6.5.2 | [UC.by_height](../lean/UniversalCompressible/Planes.lean#L108) | Integrate across plane slices to obtain a smooth profile |
| §6.5.2 | [UC.straight_planar](../lean/UniversalCompressible/Planes.lean#L137) | A planar straight field depends only on height |
| §6.7 | [UC.tests_form](../lean/UniversalCompressible/OneLine.lean#L65) | Extend the eigenvector equation through stationary regions |
| §6.7 | [UC.line_tests_iff](../lean/UniversalCompressible/OneLine.lean#L132) | Two directional tests recover all of (6.3) |
| Theorem 6.6(i) | [UC.simple_line](../lean/UniversalCompressible/OneLine.lean#L148) | Uniformity for simple spectrum |
| Theorem 6.6(ii) | [UC.axial_line](../lean/UniversalCompressible/OneLine.lean#L201) | Uniform or repeated-plane profile |
| Theorem 6.6(iii) | [UC.spherical_line](../lean/UniversalCompressible/OneLine.lean#L214) | Zero acceleration and zero spreading |

## Bundles and rows

| Paper | Declaration | Mathematical step |
| --- | --- | --- |
| §6.6.1 | [UC.Transversal.equiv](../lean/UniversalCompressible/Fibres.lean#L49) | Changing parametrization to unit vertical speed |
| §6.6.1 | [UC.chord](../lean/UniversalCompressible/Fibres.lean#L84) | Constant direction along the straight segment |
| Eq. (6.9) | [UC.area_poly](../lean/UniversalCompressible/Cut.lean#L20) | Determinant of the cut map |
| Eq. (6.10) | [UC.area_iff](../lean/UniversalCompressible/Cut.lean#L24) | Constant infinitesimal area iff trace and determinant vanish |
| Theorem 6.3 | [UC.theorem6_3](../lean/UniversalCompressible/Cut.lean#L146) | Universal iff straight cut representation and planar slope equations |
| Proposition 6.4 | [UC.Rows.conserved](../lean/UniversalCompressible/Rows.lean#L115) | Differentiated transport system and the two conserved quantities |
| Proposition 6.4 | [UC.Rows.regular_chord](../lean/UniversalCompressible/Chords.lean#L98) | Regularity and constant slope along each full chord in an open convex domain |
| Theorem 6.5 | [UC.Rows.select_axes](../lean/UniversalCompressible/Noncrossing.lean#L131) | A bounded slope chart exists at a stationary accumulation |
| Theorem 6.5 | [UC.Rows.extend_labels](../lean/UniversalCompressible/Labels.lean#L16) | Lipschitz extension of the regular labels |
| Theorem 6.5 | [UC.Rows.row_transport](../lean/UniversalCompressible/Labels.lean#L85) | Transport on stationary segments as well as regular chords |
| Eq. (6.12) | [UC.Rows.row_integral](../lean/UniversalCompressible/Construction.lean#L75) | Integrate the derivative along the label axis |
| Theorem 6.5 | [UC.Rows.coverage](../lean/UniversalCompressible/Construction.lean#L92) | Every nearby point has a unique label |
| Theorem 6.5 | [UC.Rows.theorem6_5](../lean/UniversalCompressible/FullRows.lean#L96) | Equivalence with the Lipschitz row description for smooth fields |
| Proposition 6.4 | [UC.Rows.regular_origin](../lean/UniversalCompressible/Bundle.lean#L15) | Smooth data at a regular point in suitable coordinates |
| Theorems 6.3–6.5 | [UC.Rows.universal_rows](../lean/UniversalCompressible/Bundle.lean#L90) | Three-dimensional universality iff the actual cut admits row data |

## Two preferred lines

| Paper | Declaration | Mathematical step |
| --- | --- | --- |
| §7.6 | [UC.Frame.third](../lean/UniversalCompressible/Frame.lean#L38) | Straightness and zero divergence of the third axis |
| Eq. (7.5) | [UC.Flow.stationary](../lean/UniversalCompressible/Frame.lean#L123) | At least one derivative vanishes |
| §7.6.1 | [UC.fill_slice](../lean/UniversalCompressible/Continuation.lean#L40) | Propagation of regular plane slices |
| §7.6.1 | [UC.separate](../lean/UniversalCompressible/Continuation.lean#L95) | Two different active labels cannot accumulate together |
| §7.6.1 | [UC.fixed_axis](../lean/UniversalCompressible/Continuation.lean#L138) | Local fixed axis through the marked particle |
| Theorem 7.1 | [UC.orthotropic](../lean/UniversalCompressible/Orthotropic.lean#L77) | Uniform frame or any of three fixed axes with compatible plane |
| Theorems 7.1 and 8.1(i) | [UC.simple_excludes](../lean/UniversalCompressible/Orthotropic.lean#L95) | No compatible plane at simple spectrum |
| Theorems 7.1 and 8.1(ii) | [UC.compatible_axial](../lean/UniversalCompressible/Orthotropic.lean#L103) | Normal parallel to the simple axis |
| Theorems 7.1 and 8.1(iii) | [UC.compatible_spherical](../lean/UniversalCompressible/Orthotropic.lean#L132) | Every unit normal allowed |
| §7.7 | [UC.ortho_tests](../lean/UniversalCompressible/Orthotropic.lean#L189) | Combined test separates the two line equations |
| §8.6 | [UC.gram_schmidt](../lean/UniversalCompressible/Monoclinic.lean#L57) | Derive the perpendicular frame and the fixed coefficients |
| §8.6 | [UC.orthogonalize](../lean/UniversalCompressible/Monoclinic.lean#L87) | The mixed force locks the common normal |
| §8.7 | [UC.angle_test](../lean/UniversalCompressible/Monoclinic.lean#L137) | The volume-angle force fixes the squared cosine |
| §8.7 | [UC.mono_tests](../lean/UniversalCompressible/Monoclinic.lean#L194) | Five directional conditions after the two placement tests |
| §8.7 | [UC.mono_six](../lean/UniversalCompressible/Monoclinic.lean#L198) | Four directional conditions for prescribed opening |
| Theorem 8.1 | [UC.monoclinic](../lean/UniversalCompressible/Monoclinic.lean#L202) | Uniform oblique layout or a common compatible normal |

## Classification and sufficient tests

| Paper | Declaration | Mathematical step |
| --- | --- | --- |
| §4, Table 2 | [UC.adj_pos](../lean/UniversalCompressible/Classification.lean#L31) | Positive volume multiplier for orientation-preserving placements |
| §6.3 | [UC.spectra](../lean/UniversalCompressible/Classification.lean#L50) | Exhaustion of the three stretch spectra |
| Theorem 6.6 | [UC.theorem6_6](../lean/UniversalCompressible/Classification.lean#L86) | Universal placement and single-line form |
| Theorem 6.6(i) | [UC.ti_simple](../lean/UniversalCompressible/Classification.lean#L91) | Universal iff affine with uniform line |
| Theorem 6.6(ii) | [UC.ti_axial](../lean/UniversalCompressible/Classification.lean#L95) | Universal iff affine with uniform line or plane profile |
| Theorem 6.6(iii) | [UC.ti_spherical](../lean/UniversalCompressible/Classification.lean#L99) | Universal iff affine and straight with zero spreading |
| Theorem 7.1 | [UC.theorem7_1](../lean/UniversalCompressible/Classification.lean#L104) | Universal iff affine and classified orthotropic frame |
| Theorem 8.1 | [UC.theorem8_1](../lean/UniversalCompressible/Classification.lean#L111) | Universal iff affine and classified oblique layout |
| Table 4, §6.7 | [UC.four_tests](../lean/UniversalCompressible/Trials.lean#L144) | Four actual polynomial laws for transverse isotropy |
| Table 4, §7.7 | [UC.five_tests](../lean/UniversalCompressible/Trials.lean#L153) | Five actual polynomial laws for orthotropy |
| Table 4, §8.7 | [UC.six_tests](../lean/UniversalCompressible/Trials.lean#L165) | Six laws under the prescribed-opening hypothesis |
| Table 4, §8.7 | [UC.seven_tests](../lean/UniversalCompressible/Trials.lean#L176) | Seven laws with initially unknown opening |

## Cauchy responses and reinforcement

| Paper | Declaration | Mathematical step |
| --- | --- | --- |
| §9.1 | [UC.adj_polynomial](../lean/UniversalCompressible/Cauchy.lean#L15) | Coefficient identity for the Cauchy basis |
| §9.1 | [UC.cauchy_ti](../lean/UniversalCompressible/Cauchy.lean#L111) | Common Cauchy response functions for one line |
| §9.1 | [UC.cauchy_pair](../lean/UniversalCompressible/Cauchy.lean#L103) | Common Cauchy response functions for two lines |
| §9.2 | [UC.Example.nonuniform](../lean/UniversalCompressible/Reinforcement.lean#L71) | The rotating preferred direction is nonuniform at the origin |
| §9.2 | [UC.Example.reinforcement](../lean/UniversalCompressible/Reinforcement.lean#L81) | Zero interior force at identity for the three anisotropic classes |
