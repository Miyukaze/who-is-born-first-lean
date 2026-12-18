# Exact shape on the open square

**Level P1.** This project proves Theorem 8.2 of B. Vignali, *Who is born first? Limit shapes for uniform linear extensions of sprinkled causal sets*, Zenodo, 2026, [doi:10.5281/zenodo.25382130](https://doi.org/10.5281/zenodo.25382130), p. 85. Section 2.3 defines the class and the functional. Sections 8.1–8.3 give the original argument.

## The statement

Let $Q=(0,1)^2$. Suppose $f:Q\to[0,1]$ is nondecreasing in each variable separately. There are no boundary conditions. Both partial derivatives exist and are nonnegative almost everywhere for Lebesgue measure. With $\log 0=-\infty$, the positive part of the logarithm is integrable and

$$
\mathcal J[f] = \int_Q \log(f_u f_v)\,du\,dv \le -\log 2.
$$

Equality holds if and only if **every** $(u,v)\in Q$ satisfies

$$
f(u,v)=\Phi\!\left(\frac{\Phi^{-1}(u)+\Phi^{-1}(v)}{\sqrt{2}}\right).
$$

Here $\Phi$ is the standard normal distribution function. The theorem includes admissibility of this function, so specializing the equivalence to the displayed profile gives attainment.

## Reading the Lean statement

The sole comparison target is `Shape.exact_shape`. The two top-level modules are alternatives. Import `Solution` alone to use the result. The public definitions in `Shape/Basic.lean` are repeated in the self-contained `Challenge.lean`.

| Lean name in namespace `Shape` | Mathematical meaning |
| --- | --- |
| `square` | Product of the restrictions of one-dimensional Lebesgue measure to $(0,1)$, equal to Lebesgue measure restricted to $Q$ |
| `Admissible` | Range bound and two separate monotonicity conditions only on $Q$ |
| `Phi`, `probit`, `star` | Mathlib's CDF of `gaussianReal 0 1`, its inverse on $(0,1)$, and the proposed maximizer |
| `partialU`, `partialV` | Ordinary one-dimensional derivatives with the other coordinate held fixed |
| `logProduct` | Real auxiliary logarithm, with Mathlib's zero convention |
| `logCost` | Negative part of the extended logarithm, infinite at zero |
| `energy` | Extended real value of $\mathcal J$ |

The arbitrary extension of $f$ outside $Q$ has no effect on derivatives at interior points. The theorem proves almost everywhere differentiability and measurability of the partials. It requires no measurability hypothesis on $f$. In particular, the argument allows discontinuities.

The finite branch of `energy` requires both strict positivity of the product almost everywhere and integrability of the real logarithm. Otherwise its value is $-\infty$. The compared theorem verifies this definition by proving that the energy is the finite integral of the positive part minus the extended integral of `logCost`. In particular a constant function has energy $-\infty$, even though its auxiliary real logarithm vanishes identically.

## Proof guide

1. **Gaussian coordinates.** `Shape/Gaussian.lean` proves that the CDF has strictly positive derivative, has range $(0,1)$ and sends the standard Gaussian law to uniform measure. `Shape/Coordinates.lean` transfers the partial derivatives using the local inverse.
2. **Measurability.** `Shape/Slices.lean` tests first-order estimates on rational points. Monotonicity extends them to real points. The countable test justifies Fubini even when a jointly Borel representative of the original function has not been chosen.
3. **Flux.** Write $F(x,y)=f(\Phi(x),\Phi(y))$ and let $\varphi$ be the normal density. In `Shape/Flux.lean`, for $h>0$ the two differences at $(t,t+d)$ combine as

   $$
   \frac{F(t+h,t+d)-F(t,t+d-h)}{h}
   =\frac{g(t+h)-g(t)}{h},\qquad g(t)=F(t,t+d-h).
   $$

   Since $g$ is monotone with values in $[0,1]$, the integral on each finite interval is at most one by cancellation. Fatou's lemma gives the diagonal bound in the limit. Integrating with the weight $\sqrt 2\,\varphi(d/\sqrt 2)$ gives the flux bound of two. This replaces the cutoff and Stieltjes calculation in Step 4.
4. **Sharp bound.** `Shape/Comparison.lean` reduces the optimal log product to $-\log 2-xy$ in Gaussian coordinates. The mixed term has mean zero. The logarithmic tangent inequality bounds the general integrand and is strict if the vertical derivative differs from its optimal value.
5. **Uniqueness.** In `Shape/Rigidity.lean`, equality of vertical derivatives almost everywhere on a good line implies that $F-F^*$ is nondecreasing there. Indeed, the integral of a monotone function's derivative is bounded by its increment. The endpoint limits of $F^*$ and the range of $F$ force that difference to vanish. Density of the good lines and monotonicity recover every point. `Shape/Energy.lean` handles infinite values and assembles these estimates.

## Build and verification

Lean and Mathlib are both pinned to **v4.36.0**. From the project root run

```sh
lake exe cache get
lake build
```

The only expected incomplete-proof warning comes from the deliberate Palomar placeholder in `Challenge.lean`. To inspect the proof dependencies run

```sh
printf 'import Solution\n#print axioms Shape.exact_shape\n' | lake env lean --stdin
```

The dependencies are `propext`, `Classical.choice` and `Quot.sound`. On a Linux host with working Bubblewrap isolation, run `lake comparator` from the project root. The empty `definition_names` array is intentional. That array is for definition holes. The ten definitions here are fixed, so Comparator checks their bodies as dependencies of the statement.

During preparation, Lake built the project with local copies of the pinned dependencies. The regular sandboxed Comparator launcher could not mount its temporary filesystem in that environment. The exported modules were checked directly with the bundled Lake comparison and axiom checks. All ten definition bodies were also compared separately. Lean's checker, NanoDa and con-ron accepted the solution export independently. These local checks do not constitute a Palomar registration or an independent mathematical review.

## License

Apache-2.0. See [LICENSE](LICENSE).
