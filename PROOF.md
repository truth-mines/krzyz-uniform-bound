# Mathematical proof overview

This document explains the mathematical proof formalized in `KrzyzUniformBound/` and links each step to its Lean declaration.

## Problem statement

Let $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ denote the open unit disk (`Metric.ball (0 : ℂ) 1`). Suppose $f : \mathbb{D} \to \mathbb{C}$ is holomorphic, satisfies $f(z) \ne 0$ and $|f(z)| \le 1$ on $\mathbb{D}$, and has Taylor expansion $f(z) = \sum_{n=0}^{\infty} a_n z^n$ around $0$, where $a_n = f^{(n)}(0) / n!$.

We prove that for every integer $n \ge 1$,

$$|a_n| \le C_{\mathrm{exact}} := \frac{10}{13}\left(1 - \frac{1}{\pi}\arccos\frac{10}{13}\right) + \frac{\sqrt{69}}{13\pi} + \frac{18}{91\pi} < \frac{86587}{100000}.$$

The argument has two halves: a complex-analytic reduction to boundary cosine integrals of $N$-atomic singular inner functions ($N \le n$), and a real-analytic oscillation estimate driven by the Cotangent-Cauchy-Schwarz inequality and a layer-cake differential inequality.

## Step 1. Negative-logarithm representation

Module: `KrzyzUniformBound/LogRepresentation.lean` (`exists_holomorphic_neg_log`).

By the maximum modulus principle (`Complex.eq_const_of_exists_max`), if $|f(z_0)| = 1$ at some $z_0 \in \mathbb{D}$, then $f$ is constant on $\mathbb{D}$ and $a_n = 0$ for all $n \ge 1$. Otherwise $|f(z)| < 1$ everywhere on $\mathbb{D}$. Because $\mathbb{D}$ is convex and $f$ never vanishes, the logarithmic derivative $f'/f$ has a holomorphic primitive $q$ on $\mathbb{D}$ with $q(0) = 0$. Differentiating $f(z) e^{-q(z)}$ gives $0$, so $f(z) = f(0) e^{q(z)}$. Setting $\zeta = f(0) / |f(0)|$ and $p(z) = -\log|f(0)| - q(z)$ produces

$$f(z) = \zeta \exp(-p(z)), \qquad |\zeta| = 1, \quad \operatorname{Im} p(0) = 0, \quad \operatorname{Re} p(z) > 0 \text{ on } \mathbb{D}.$$

## Step 2. Carathéodory-Toeplitz reduction to atomic singular inner functions

Module: `KrzyzUniformBound/CaratheodoryToeplitz.lean` (`exists_atomic_dominating_coeff`).

Fix $n \ge 1$ and $0 < \rho < 1$, and define $p_\rho(z) = p(\rho z)$, which is holomorphic on the closed unit disk with strictly positive real part $u(\theta) = \operatorname{Re} p_\rho(e^{i\theta}) > 0$ on $\partial\mathbb{D}$. The Fourier coefficients $c_k = \frac{1}{2\pi}\int_0^{2\pi} u(\theta) e^{-ik\theta}\,d\theta$ match the Taylor coefficients of $p_\rho$: $c_0 = p_\rho(0) > 0$ and $p_\rho^{(k)}(0) / k! = 2 c_k$ for $k \ge 1$.

The $(n+1) \times (n+1)$ Hermitian Toeplitz matrix $T_{jk} = c_{k-j}$ is strictly positive definite because $\sum_{j,k} \bar{v}_j T_{jk} v_k = \frac{1}{2\pi}\int_0^{2\pi} u(\theta) \left|\sum_j v_j e^{ij\theta}\right|^2 d\theta > 0$ for every nonzero $v \in \mathbb{C}^{n+1}$. Let $\lambda_{\min} > 0$ be the smallest eigenvalue of $T$, and form the positive-semidefinite singular Toeplitz matrix $T' = T - \lambda_{\min} I$, whose rank satisfies $N \le n$.

- If $N = 0$, then $T' = 0$, so $p_\rho^{(k)}(0) = 0$ for $1 \le k \le n$, which forces $(e^{-p_\rho})^{(n)}(0) = 0$.
- If $1 \le N \le n$, the Toeplitz shift relation on the $N$-dimensional image of $T'$ induces a unitary operator on $\mathbb{C}^N$. Spectral diagonalization yields $N$ distinct unit-circle eigenvalues $e^{i t_0}, \dots, e^{i t_{N-1}}$ with strictly increasing angles $t_0 < \dots < t_{N-1} < t_0 + 2\pi$ and positive weights $m_j > 0$ (`AtomicConfig`). The atomic Herglotz function

  $$h(z) = \sum_{j=0}^{N-1} m_j \frac{e^{i t_j} + z}{e^{i t_j} - z}$$

  satisfies $p_\rho^{(k)}(0) = h^{(k)}(0)$ for every $1 \le k \le n$ and $p_\rho(0) = h(0) + \lambda_{\min}$. By Leibniz induction on the derivatives of $e^{-p_\rho}$ and $f^*(z) = e^{-h(z)}$ (`atomicInner`), matching derivatives of orders $1, \dots, n$ yields

  $$\left|a_n\bigl(e^{-p_\rho}\bigr)\right| = e^{-\lambda_{\min}} \left|a_n(f^*)\right| \le \left|a_n(f^*)\right|.$$

## Step 3. Boundary cosine integral and radial limit

Module: `KrzyzUniformBound/AtomicBoundaryIntegral.lean` (`atomicInner_coeff_eq_cos_integral`, `krzyz_reduction_to_atomic_cos_integral`).

Away from the atom angles $t_j \pmod{2\pi}$, as $r \to 1^-$ the atomic singular inner function $f^*(r e^{i\theta})$ converges pointwise to $e^{i\varphi(\theta)}$ with boundary phase

$$\varphi(\theta) = -\sum_{j=0}^{N-1} m_j \cot\left(\frac{\theta - t_j}{2}\right)$$

(`atomicPhase`). Since $|f^*(r e^{i\theta})| \le 1$ on $\mathbb{D}$, applying Cauchy's integral formula on circles $|z| = r_k = 1 - 1/(k+2)$, rotating by $e^{-i\theta_0}$ so the coefficient becomes nonnegative real, passing $k \to \infty$ by dominated convergence, and using $2\pi$-periodicity yields

$$|a_n(f^*)| = \frac{1}{2\pi} \int_{t_0}^{t_0 + 2\pi} \cos\bigl(\varphi(\theta) - n\theta - \theta_0\bigr)\,d\theta.$$

Combining this identity with Step 2 for $\rho_k = 1 - 1/(k+2)$ and letting $k \to \infty$ gives `krzyz_reduction_to_atomic_cos_integral`: any bound $C \ge 0$ valid for all $N$-atomic cosine integrals ($N \le n$) implies $|a_n(f)| \le C$ for every bounded nonvanishing holomorphic $f$ on $\mathbb{D}$.

## Step 4. Cotangent-Cauchy-Schwarz inequality and layer-cake ODE

Module: `KrzyzUniformBound/SlopeDistribution.lean` (`cotangent_cauchy_schwarz`, `slopeCumul_ge_sqrt`).

Away from the atom angles, the derivative of $\varphi$ is strictly positive and strictly convex on each atom-free arc $(t_j, t_{j+1})$:

$$\varphi'(\theta) = \sum_{j=0}^{N-1} \frac{m_j}{2\sin^2((\theta - t_j)/2)} > 0$$

(`atomicSlope`). Because $\varphi'(\theta) \to +\infty$ at both endpoints of every arc, each arc contains a unique minimum, and for any level $\lambda > 0$ the sublevel set $E_\lambda = \{\theta \in (t_0, t_0 + 2\pi) : \varphi'(\theta) \le \lambda\}$ is a finite union of at most $N$ closed subintervals.

We prove the Cotangent-Cauchy-Schwarz inequality (`cotangent_cauchy_schwarz`): for every $\lambda > 0$,

$$\int_{E_\lambda} \varphi'(\theta)\,d\theta \le \lambda \left|S_\lambda\right|, \qquad S_\lambda = \{\theta \in (t_0, t_0 + 2\pi) : \varphi'(\theta) > \lambda\}.$$

To prove it, if $E_\lambda$ has positive measure we rotate the base period to a point inside $E_\lambda$ (`AtomicConfig.shiftAfter`) so every connected component $[a, b]$ of $S_\lambda$ avoids wrap-around. Each term $\frac{m_j}{2\sin^2((\theta - s_j)/2)}$ has exact outer integral $m_j\bigl(\cot((a - s_j)/2) - \cot((b - s_j)/2)\bigr) \le m_j \cot\bigl((b - a)/2\bigr)$ outside $(a, b)$. On $(a, b)$ each point satisfies $\varphi' \ge \lambda$, and by Cauchy-Schwarz across the block endpoints the total sublevel integral contributed by atoms inside $[a, b]$ is at most $\lambda(b - a)$. Summing over the disjoint superlevel blocks yields the inequality.

Define the normalized tail distribution $S(t) = \frac{1}{2\pi}|S_{t n}|$ (`slopeTail`) and its cumulative integral $I(t) = \int_0^t S(u)\,du$ (`slopeCumul`). By layer-cake integration (`slopeCumul_eq_integral_min`),

$$I(t) = \frac{1}{2\pi n} \int_{E_{t n}} \varphi'(\theta)\,d\theta + t S(t).$$

Applying `cotangent_cauchy_schwarz` at $\lambda = t n$ gives $I(t) \le 2 t S(t) = 2 t I'(t)$ for all $t > 0$. Therefore $t \mapsto I(t) / \sqrt{t}$ is nondecreasing on $[1, \infty)$, proving

$$I(\gamma) \ge I(1) \sqrt{\gamma} \qquad (\gamma \ge 1)$$

(`slopeCumul_ge_sqrt`), with $I(1) \in [0, 1]$ (`slopeCumul_mem_Icc`).

## Step 5. Sublevel and superlevel oscillation loss bounds

Module: `KrzyzUniformBound/OscillatoryBounds.lean` (`atomic_cos_integral_le_exact`).

Write $g(\theta) = \varphi(\theta) - n\theta - \theta_0$ and decompose

$$1 - \frac{1}{2\pi}\int_{t_0}^{t_0+2\pi} \cos g(\theta)\,d\theta = \frac{1}{2\pi}\int_{\{\varphi' < n\}} (1 - \cos g)\,d\theta + \frac{1}{2\pi}\int_{\{\varphi' > n\}} (1 - \cos g)\,d\theta.$$

Introduce the convex oscillation-loss kernel

$$H(\Delta) = \Delta - 2\sin\bigl(\min(\pi/2, \Delta/2)\bigr), \qquad \Delta \ge 0$$

(`oscH`), which is continuously differentiable, nondecreasing, and convex on $[0, \infty)$. On any interval $[a, b]$ where $g$ is monotone with total phase variation $\Delta = |g(b) - g(a)|$, the fundamental theorem of calculus for $\sin(g)$ gives $\int_a^b |g'(\theta)| \cos g(\theta)\,d\theta \le 2\sin(\min(\pi/2, \Delta/2))$, hence

$$\int_a^b |g'(\theta)|\bigl(1 - \cos g(\theta)\bigr)\,d\theta \ge H(\Delta).$$

1. **Sublevel loss on $\{\varphi' < n\}$** (`sublevelLoss_bound`): here $g'(\theta) = \varphi'(\theta) - n < 0$, so $|g'| \le n$ and the integral of $|g'|$ over $\{\varphi' < n\}$ is $2\pi n (1 - I(1))$. Since $\{\varphi' < n\}$ consists of at most $N \le n$ open intervals, summing over the $N$ components and applying discrete Jensen to $H$ yields

   $$\frac{1}{2\pi}\int_{\{\varphi' < n\}} (1 - \cos g)\,d\theta \ge \frac{1}{2\pi} H\bigl(2\pi(1 - I(1))\bigr).$$

2. **Superlevel loss on $\{\varphi' > n\}$** (`superlevelLoss_bound`): fix truncation parameter $\gamma = 100/9$ (so $\sqrt{\gamma} = 10/3$ and $\gamma - 1 = 91/9$). On $\{\varphi' > n\}$, $g'(\theta) = \varphi'(\theta) - n > 0$ and the set decomposes into at most $2N \le 2n$ open intervals on which $\varphi'$ is monotone. On each compact subinterval $[a, b]$ where $g'$ is monotone, writing $1 - \cos g$ via a compact-rectangle Fubini integral in $(\theta, t)$ with $t \in [1, \gamma]$ and applying FTC and integral Jensen to $H$ produces

   $$\int_a^b (1 - \cos g)\,d\theta \ge \frac{1}{(\gamma - 1)n} \int_1^\gamma H\bigl(\Delta_t\bigr)\,dt,$$

   passed to the open intervals by dominated convergence. Summing across the $2N \le 2n$ pieces and using $I(\gamma) \ge I(1)\sqrt{\gamma}$ (`slopeCumul_ge_sqrt`) gives the superlevel loss lower bound at $\gamma = 100/9$.

## Step 6. Exact maximization and rational enclosure

Modules: `KrzyzUniformBound/OscillatoryBounds.lean` (`exact_max_bound`, `atomic_cos_integral_le_exact`), `KrzyzUniformBound/NumericBound.lean` (`krzyzBoundExact_lt_rat`), and `KrzyzUniformBound/UniformBound.lean` (`krzyz_uniform_bound_exact`, `krzyz_uniform_bound_lt`, `krzyz_uniform_bound`).

Let $x = I(1) \in [0, 1]$.

- If $x \le 1/2$, then $2\pi(1 - x) \ge \pi$, so the sublevel loss alone gives $\frac{1}{2\pi}\int \cos g \le 1 - (1 - x) + 1/\pi \le 1/2 + 1/\pi \le C_{\mathrm{exact}}$ (`half_add_inv_pi_le_krzyzBoundExact`).
- If $x \in [1/2, 1]$, combining the sublevel and superlevel loss bounds at $\gamma = 100/9$ yields

  $$\frac{1}{2\pi}\int_{t_0}^{t_0+2\pi} \cos g(\theta)\,d\theta \le \frac{10}{13} x + \frac{\sin(\pi x)}{\pi} + \frac{18}{91\pi}.$$

  The derivative $\frac{10}{13} + \cos(\pi x)$ vanishes uniquely on $[1/2, 1]$ at $x^* = 1 - \frac{1}{\pi}\arccos\frac{10}{13}$, where $\sin(\pi x^*) = \sqrt{1 - (10/13)^2} = \frac{\sqrt{69}}{13}$, achieving the exact maximum

  $$C_{\mathrm{exact}} = \frac{10}{13}\left(1 - \frac{1}{\pi}\arccos\frac{10}{13}\right) + \frac{\sqrt{69}}{13\pi} + \frac{18}{91\pi} \approx 0.8658611630.$$

In `NumericBound.lean`, elementary alternating Taylor inequalities on $[0, \infty)$ prove $\cos(69315/100000) > 10/13$ (6th-order lower bound) and $\cos(7/10) < 10/13$ (4th-order upper bound), giving $69315/100000 < \arccos(10/13) < 7/10$. Combining these with $8 < \sqrt{69} < 830663/100000$ and Mathlib's `Real.pi_gt_d6` ($3.141592 < \pi$) proves $C_{\mathrm{exact}} < 86587/100000$ (`krzyzBoundExact_lt_rat`). `UniformBound.lean` combines `krzyz_reduction_to_atomic_cos_integral`, `atomic_cos_integral_le_exact`, and `krzyzBoundExact_lt_rat` to deduce `krzyz_uniform_bound_exact`, `krzyz_uniform_bound_lt`, and `krzyz_uniform_bound`.
