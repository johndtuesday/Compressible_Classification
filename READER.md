# Following the proof

Use the [linked proof index](verification/index.md) to jump to individual declarations, or download the [tabular map](paper-lean-map.tsv). All declarations live in the namespace `UC`. The index points to mathematical steps, so a single paper result may correspond to several entries.

## Read one theorem before reading the proof

Start with the statement of [Theorem 8.1](lean/UniversalCompressible/Classification.lean#L111), where the role of the opening is easiest to miss.

```lean
theorem theorem8_1 (hp : Placement p c) (h : Oblique p u v) :
    UniversalPair p c u v ↔ Affine p c ∧ MonoForm p (strainOp (F c p)) u v
```

Read the symbols from left to right. The marked particle is `p`, the placement is `c`, and the two local unit representatives are `u` and `v`. The names `hp` and `h` stand for the two hypotheses. Expand [Oblique](lean/UniversalCompressible/Monoclinic.lean) first. At the marked particle the squared cosine lies strictly between zero and one. There is no assumption that the opening stays fixed.

The double arrow means the proof must go both ways. On the left, [UniversalPair](lean/UniversalCompressible/Material.lean) quantifies over every smooth common energy through [Universal](lean/UniversalCompressible/Energies.lean). On the right, the placement is affine and the layout satisfies [MonoForm](lean/UniversalCompressible/Monoclinic.lean#L133). Expanding that last definition exposes the **conclusion** that the signed cosine is locally constant. The remaining choice is a uniform pair or two profiles turning in one compatible plane.

To see what detects the opening, compare `six_tests` with `seven_tests` in [Trials.lean](lean/UniversalCompressible/Trials.lean). In the former, constant opening is a hypothesis. In the latter, the extra test is the product $I_3 I_9$. The opening invariant $I_9$ has zero derivative with respect to strain. Multiplying by the volume invariant makes the opening enter the stress as a coefficient. Taking the material gradient of that coefficient is what detects a changing opening.

| Lean expression | Mechanics interpretation |
| --- | --- |
| `F c p` | The matrix of the placement gradient at the marked particle |
| `strainOp (F c p)` | The linear action of the right Cauchy–Green tensor |
| `D u x z` | The derivative of the direction field at x applied to z |
| `∀ᶠ x in 𝓝 p, ...` | The statement holds throughout some neighborhood of p |
| `ConstantNear p f` | The value of f agrees with its value at p on a neighborhood |
| `Eqm p P` | The reference divergence of the stress vanishes locally |

## The placement comes first

Read `Placement`, `Affine` and `Two` in [Isotropic.lean](lean/UniversalCompressible/Isotropic.lean). A neighborhood in the paper appears as `∀ᶠ x in 𝓝 p`. It can shrink, but it always contains the marked particle. A statement proved only at regular points would be insufficient for this purpose.

For Theorem 5.2 the first Piola tensor is obtained by taking the Fréchet derivative of the common stored energy with respect to the entries of the deformation gradient. The two tests give the stresses F and I₁F. From their divergences and the positive determinant, the placement is harmonic and I₁ has zero gradient. Applying the Laplacian to I₁ leaves a sum of nonnegative squares, each of which must vanish. The mean value theorem then gives a single linear map and translation on a ball.

## The first restriction on a line

In [Geometry.lean](lean/UniversalCompressible/Geometry.lean), `D u x v` differentiates the field u at x in the direction v. The two terms of `dy u u` are perpendicular for a unit field. Vanishing of the sum forces both zero acceleration and zero divergence. To see why derivatives in a whole neighborhood matter, look at `trace_square`. It differentiates the acceleration and commutes the second derivatives, using zero divergence on that neighborhood to remove the transport term. A balance imposed at just one point does not supply those differentiated equations. The proof of `rank_one` in [Equations.lean](lean/UniversalCompressible/Equations.lean) builds the two perpendicular factors explicitly.

## Testing one preferred direction

Once the two placement tests have forced affineness, use the reference body in §6.3. In [Algebra.lean](lean/UniversalCompressible/Algebra.lean) supply the fixed right strain C and the volume multiplier J = I₃C⁻¹. Throughout this code J names that **operator**, not the scalar Jacobian. The proof uses C's symmetry and J's positive quadratic form. The input interface allows any pair with those properties. Use the physical pair for the paper.

The mixed test H₁ contributes the weighted dyad force and J applied to the gradient of the squared fiber stretch. A multiple of the already balanced dyad force can be dropped. The proof pairs the remaining equation with the gradient itself. Since the derivative L of the director satisfies L² = 0 and LN = 0, the first two pairings vanish. Positivity then forces the gradient to vanish. The common left and right kernel calculation in `Transverse.kernel` gives the principal direction at each regular point. This replaces the paper's choice of a rank-one factorization.

The residual C N − d N is constant on the neighborhood. At regular points its derivative vanishes by the local eigenvector identity. At stationary points it vanishes because DN does. If there is variation anywhere arbitrarily close to the marked particle, the residual is zero there and hence zero everywhere nearby. See `tests_form` in [OneLine.lean](lean/UniversalCompressible/OneLine.lean).

The spectrum is expressed by its action. `Simple` rules out a perpendicular pair of nonzero eigenvectors for the same eigenvalue, `Axial` uses C = d I + (e − d) m ⊗ m for a fixed unit m, and `Spherical` uses C = d I. For a unit field `Plane` means perpendicularity to m and zero derivatives tangent to the planes of constant height. [Planes.lean](lean/UniversalCompressible/Planes.lean) proves the resulting representation by a smooth vector function of height. Expressing that unit circle by an angular coordinate is unnecessary.

The equal-stretch entry uses (6.4) as the intrinsic description of the bundle. The separate cut, area and straight-row constructions are not needed in the proof of this entry.

## What changes for a second direction

[Frame.lean](lean/UniversalCompressible/Frame.lean) records the turning rate about u as nonvanishing of the vector Dv(u). The skew relation comes from differentiating the orthogonality of the axes. The square-zero theorem for each axis then rules out two simultaneous turning mechanisms.

This is a pointwise conclusion. In [Continuation.lean](lean/UniversalCompressible/Continuation.lean) the proof keeps the pair (u,Dv) fixed in an active slice. Its equality to the initial pair is closed by continuity and open in the slice by the derivative argument. Connectedness propagates it. The two-normal intersection formula then excludes a change of label arbitrarily close to the particle. This is the role of Figure 16.

In [Orthotropic.lean](lean/UniversalCompressible/Orthotropic.lean), `About p C u v w` fixes u, with v and w turning in the plane normal to u. `Compatible C m` means C acts by a single scalar throughout the plane normal to m. The three short spectrum lemmas explain the whole table. A simple spectrum precludes that plane. For an axial strain its normal spans the simple axis. In the spherical case every normal works. These same lemmas apply to the oblique case.

The two nonstationary dyads have opposite first derivatives when the third axis is fixed. In `G_cancel`, the corresponding stretch gradients and strain-weighted forces cancel. Combining this with the tested sum G₁ + 2G₂ gives zero for each term.

[Monoclinic.lean](lean/UniversalCompressible/Monoclinic.lean) starts with two independently supplied smooth unit fields. The strict inequalities on their squared cosine hold at the marked particle. The angle test gives constant squared cosine, then continuity gives a constant signed cosine q locally. Only then does the proof construct v by Gram–Schmidt with s = √(1 − q²). The mixed equation locks w, the common perpendicular, so the first two directions have the form u and q u + s v. The argument does not infer constant opening from the dyad forces alone.

## Return to equilibrium for arbitrary stored energies

For the main results start at [Classification.lean](lean/UniversalCompressible/Classification.lean) and [Trials.lean](lean/UniversalCompressible/Trials.lean). Their statements take a smooth orientation-preserving placement and the stated unit fields, with their prescribed orthogonality or obliquity. The physical operators are constructed from the gradient. The proof of `spectra` uses an orthogonal eigenpair, when there is one, and its common perpendicular. This suffices to exhaust the three multiplicities without assuming a principal basis.

[Material.lean](lean/UniversalCompressible/Material.lean) encodes Table 2 as the constitutive stress formula. The nominal stress divided by two is the sum of the partial derivatives of W times the columns of F Tᵢ. Multiplication of every stress by a fixed nonzero scalar does not change equilibrium. [Stress.lean](lean/UniversalCompressible/Stress.lean) takes actual derivatives of these columns. [Energies.lean](lean/UniversalCompressible/Energies.lean) takes the derivatives of W. [Variation.lean](lean/UniversalCompressible/Variation.lean) checks all nine entries of Table 2 along an arbitrary differentiable matrix path with the layout fixed. [Work.lean](lean/UniversalCompressible/Work.lean) applies the chain rule to W and proves that the resulting derivative is the contraction of twice the stored stress with the path velocity. The isotropic file separately differentiates the composite energy in F itself.

All nine slots are present, indexed from zero. For a single line the auxiliary second field is zero. For perpendicular lines q vanishes identically. Thus all extra slots have zero tensor and constant value. An energy can ignore the extra arguments, and restriction to the fixed extra values recovers a common law on the smaller state space.

The proof first uses the two placement tests, then uses volume products on the affine chart. The theorem `universal_equations` in [Equations.lean](lean/UniversalCompressible/Equations.lean) gives both implications for the unreduced equations (6.2), (7.1) and (8.1) on the original placement. Establishing affineness inside its proof avoids differentiating the inverse of a varying strain. The conclusion `UniversalPair` still quantifies over the original placement and all energies smooth at the marked invariant tuple. The first Piola law may depend on position through F and the layout alone.

The stress for I₈ includes q/2, so its reduction to the mixed equation uses a constant **nonzero** cosine. In [Trials.lean](lean/UniversalCompressible/Trials.lean) the proof first derives this from the I₃I₉ test, despite that test occurring later in the table. The polynomials appear as actual functions on the same invariant space. No minimality assertion is included.

## From a bundle to its entry rows

Start with `Rows.universal_rows` in [Bundle.lean](lean/UniversalCompressible/Bundle.lean). For a spherical strain, fix an affine placement and choose Cartesian coordinates with nonzero third component of the preferred direction at p. This is exactly the transversality needed for a cut. The third coordinate is numbered 2 in Lean. The cut passes through p, and its two coordinates have their origin there.

1. [Fibres.lean](lean/UniversalCompressible/Fibres.lean) rescales N to W = N/N₃. The proof follows a straight segment and uses Grönwall's inequality to show that the difference in directions stays zero. No separate integral-curve existence assumption enters.
2. [Cut.lean](lean/UniversalCompressible/Cut.lean) writes (6.8) backwards. Subtracting the height increment times W gives the entry point. `Charted` says W there equals W at the particle. Differentiating this relation and using the square-zero horizontal derivative proves the converse. `area_iff` compares the determinant at opposite small heights. The normal projection factor is the same at both ends of each straight fibre.
3. [Rows.lean](lean/UniversalCompressible/Rows.lean) and [Chords.lean](lean/UniversalCompressible/Chords.lean) use the regular chart a = ∂ξV₂ ≠ 0. The derivative of f in the transverse direction is c. Along a regular chord k = c/a and b = 1/a − ηk are constant. At a limit point the identity a(b + ηk) = 1 still holds with the initial b,k. This rules out a stationary end. `regular_chord` applies to any open convex domain, including a disk.
4. [Noncrossing.lean](lean/UniversalCompressible/Noncrossing.lean) exchanges the two coordinates if needed. A near-vertical chord with absolute slope at most one and a near-horizontal chord with reciprocal slope of magnitude at most one half would intersect in the larger disk. This gives a bound of two in the chosen chart. The proof avoids a subsequence argument.
5. [Labels.lean](lean/UniversalCompressible/Labels.lean) uses the real-valued Lipschitz extension theorem on the regular labels. It proves the inverse estimate and shows that each extended row transports the same slope, even through stationary regions. [Construction.lean](lean/UniversalCompressible/Construction.lean) proves local coverage, uniqueness, and the integral formula. [FullRows.lean](lean/UniversalCompressible/FullRows.lean) proves the converse without differentiating f. It pulls zero first variation back through the inverse estimate. The assembly is expressed through its two axis derivatives and copying along rows, with the equivalent integral form given in `row_integral`.

## Cauchy responses

[Cauchy.lean](lean/UniversalCompressible/Cauchy.lean) retains the common-function hypothesis of §9.1. The first three generators are I, I₁I − C and adj C. The proved polynomial identity for the adjugate makes this a triangular change from I, C and C². The extra C²-weighted dyads balance because each nonuniform line is an eigenfield with a constant eigenvalue. An explicitly position-dependent coefficient would invalidate the constant-coefficient argument.


## A check by example

In [Reinforcement.lean](lean/UniversalCompressible/Reinforcement.lean), take the identity placement and the line $u(z)=(\cos z,\sin z,0)$. Along each fiber the height stays fixed, so the direction does too. Between horizontal planes it turns. The theorem `Example.nonuniform` rules out a uniform neighborhood of the origin by testing the derivative of the sine component.

Let $v(z)=(-\sin z,\cos z,0)$. The theorem `Example.reinforcement` verifies equilibrium at every marked particle for the single line $u$, the orthogonal pair $(u,v)$ and the oblique pair $(u,(3u+4v)/5)$. The last pair has constant signed cosine $3/5$. The conclusion is zero interior force from stress. The example imposes no condition on boundary tractions or on the value of the stress itself.
