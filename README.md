# π 与 e 的代数独立性

本项目用 Lean 4 和 mathlib 研究一个具体命题：对任意二元有理系数多项式 `P`，若 `P(π, e) = 0`，则 `P = 0`。其中 `e = Real.exp 1`。

## 证明进度

| Lean 声明 | 含义 | 状态 |
| --- | --- | --- |
| `PiE.Independent` | π 和 e 在 ℚ 上代数独立 | 已定义，待证明 |
| `PiE.independent_iff` | 上述命题等价于多项式判据 | 已证明 |
| `PiE.independent_iff_integer` | 原命题等价于对每个整系数二元多项式 P 证明 P(π, e) = 0 蕴含 P = 0 | 已证明 |
| `PiE.affine_relation_eq_zero_of_certificate` | 若整数近似矩阵有整数左逆，且每行的误差总和乘以系数上界小于 1，则范围内的整数关系只能是零关系 | 已证明 |
| `PiE.det_eq_zero_of_affine_relation` | 若 a + bx + cy = 0 是非零整数关系，三条整数逼近行的两项误差均至多 ε，且 ε(\|b\| + \|c\|) < 1，则三行的行列式为零 | 已证明 |
| `PiE.exp_factorial_error` | 对每个自然数 n，显式整数 rₙ 满足 0 < n! e − rₙ ≤ (n+2)/(n+1)² | 已证明 |
| `PiE.det_factorialApproxMatrix` | 设 dₙ = pₙ₊₁ − (n+1)pₙ，三个连续整数行 (k!, pₖ, rₖ) 的行列式等于 n!(dₙ − dₙ₊₁) | 已证明 |
| `PiE.sub_mul_exp_eq_rat_of_constant_diff` | pₙ 取最接近 n!x 的整数。若从 N 起所有 dₙ 均等于同一整数 d，则 $x-de=(p_N-d r_N)/N!$ | 已证明（含所列假设） |
| `PiE.constant_diff_of_sub_mul_exp_eq_rat`、`PiE.eventually_constant_diff_iff` | 对每个整数 d，差值 dₙ 最终恒等于 d 当且仅当 x − de 为有理数。逆向给出显式起点 | 已证明 |
| `PiE.mixed_affine_relation_iff_scaled_constant_diff` | 存在 b、c 均非零的整系数关系 a + bx + ce = 0，当且仅当某个正整数倍 mx 的阶乘取整差值最终恒等于某个非零整数 | 已证明 |
| `PiE.factorialRound_error_lower_of_relation` | 若 m 为正整数、d 为整数且 mx − de 为有理数，则从显式起点起，n!x 的最近整数误差至少为 $\lvert d\rvert/(m(n+1))$ | 已证明（含所列假设） |
| `PiE.gregory_scaled_error_of_integral` | 对 n ≥ 2，若 Gregory 截断和乘以 n! 恰为整数 z，则 $(n+1)\lvert n!\pi-z\rvert>n!$ | 已证明 |
| `PiE.quadratic_relation_480` | 总次数至多 2、每个非常数项的整数系数绝对值至多 480、常数项为任意整数时，只有零多项式在 (π, e) 处取零 | 已证明 |
| `PiE.quadratic_box_has_root_1035` | 现有 π、e 区间的矩形内部，存在一个点，使某个非常数项系数绝对值最大为 1035 的非零整系数二次多项式取零 | 已证明 |
| `PiE.quadratic_1035_at_pi_exp_neg` | 上一行的具体多项式在 (π, e) 处严格小于零 | 已证明 |
| `PiE.quadratic_candidates_1035` | 非常数项系数绝对值至多 1035 的二次关系，其全部整数系数可由至多 1215 个候选行乘积向量之一还原 | 已证明 |
| `PiE.mem_heightFilteredResiduals1035`、`PiE.length_heightFilteredResiduals1035` | 按还原后的五个非常数项系数筛选，剩余列表覆盖所有高度至多 1035 的关系，长度为 27 | 已证明 |
| `PiE.quadratic_relation_1035` | 总次数至多 2、五个非常数项的整数系数绝对值至多 1035、常数项为任意整数时，只有零多项式在 (π, e) 处取零 | 已证明 |

原命题和等价判据在 [PiE.lean](PiE.lean)。有理系数多项式乘以系数的公共正分母后，在 (π, e) 处的取值是否为零保持不变；因此研究整数关系足以覆盖原命题。[二次多项式实例](PiE/Quadratic.lean) 使用[整数证书引理](PiE/IntegerCertificate.lean)，以精确有理数运算验证了六行各自的误差总和乘以 480 都小于 1。要证明原命题，仍需排除任意次数和任意系数高度的整数关系。

这组区间的精度有一个已验证的限制。取 π 区间的中点作为 x，多项式 P(x, y) = 5286 + 570x − 1035y + 855x² − 655xy − 962y² 在 e 区间下端点为正、上端点为负。由介值定理，矩形内部有零点。因此，仅凭 (π, e) 属于这个矩形，不能把统一排除范围从 480 提高到 1035。该零点的横坐标是所选的有理数中点。

为判定同一个 P 在实际点的符号，取 b = 2.71828182845904523536，u = 3.14159265358979323847。指数级数前 23 项之和给出 b ≤ e，原有的 π 上界给出 π ≤ u。分别比较两个变量可得 P(π, e) ≤ P(π, b) ≤ P(u, b) < 0。这里最后一步只涉及有理数。

对高度上界 1035，设 c 为六个系数，A 为证书矩阵。如果多项式在 (π, e) 处取零，则 z = Ac 的第五个坐标可以取 −2 到 2 的整数，其余五个坐标均只能取 −1、0、1。每个 z 唯一确定 c，包含原本没有上界的常数项。共有 5 × 3⁵ = 1215 个候选向量；去掉零向量并将正负配对后，至多有 607 对需要检验。这一步给出候选关系的必要条件。

[系数筛选](PiE/QuadraticCandidates.lean) 对每个候选向量还原六个系数，仅检验五个非常数项的绝对值。Lean 核验了列表的覆盖性和长度。27 个向量中有一个零向量，其余组成 13 对正负候选。独立的整数枚举核对了这 13 对，其中一对正是已用 `PiE.quadratic_1035_at_pi_exp_neg` 排除的多项式及其相反数。

对这 13 对候选，以 (3, 2) 为新原点，把每个 P 展开成关于 x − 3、y − 2 的多项式。同一个平移后的一次项会合并来自原线性项和二次项的贡献。使用已证的 e 下界 b 和原有的 π 区间、e 上界，Lean 用有理数计算每个候选的区间下界。对所有非零候选，P 或 −P 的下界严格为正，因而统一排除了高度至多 1035 的二次关系。该结论仍有次数和高度限制。

## 一次关系与同时逼近

给定正整数高度 H，取 ε = 1/(2H+1)。考虑所有整数行 (q,p,r)，其中 q ≥ 1，且 |p−qx|、|r−qy| 都小于 ε。如果能选出三行使行列式非零，就能排除所有 |b|、|c| ≤ H 的非零关系 a + bx + cy = 0。理由是每一行与 (a,b,c) 的点积都是整数，而关系式使这个点积等于 b(p−qx) + c(r−qy)，其绝对值至多为 2Hε < 1。每行的点积便只能为零。这一方向已在 Lean 中验证，见上表的行列式引理。

当 H 遍历所有正整数时，三行满秩的存在性**等价于 1、x、y 在 ℚ 上线性无关**。以下给出反方向的纸笔论证。假设某个 H 下选不出三条独立的行。所有合格行的 ℚ 线性张成空间就有一个非零整数法向量 (a,b,c)。对任意正整数 L，选整数 m > 1/ε，将 k = 0,…,m² 对应的点 ({kLx},{kLy}) 放入单位正方形内边长为 1/m 的 m² 个半开方格，花括号表示小数部分。若下标 i < j 对应的两点同格，取 q = (j−i)L，p = ⌊jLx⌋−⌊iLx⌋，r = ⌊jLy⌋−⌊iLy⌋。这给出一条合格行且 q ≥ L。由 aq+bp+cr = 0 得 |a+bx+cy| ≤ ε(|b|+|c|)/L。令 L 趋于无穷即得非零整数关系。有理关系可以清除分母，因此这也证明了有理系数的结论。

对 (π,e)，抽屉原理在每个精度下都能给出任意大分母的合格行。仍待证明的是其中三行的行列式非零。直接假定这一点对所有 H 成立，就已经假定了一次关系的目标。

取分母 q = n!，以 rₙ = ∑_{k=0}^n n!/k! 逼近 n! e。每个 k! 都整除 n!，所以 [`PiE.expFactorialNumerator`](PiE.lean) 可直接用自然数计算。指数级数余项给出 0 < n! e − rₙ ≤ (n+2)/(n+1)²。当 n ≥ 2 时，上界严格小于 1/2，故 rₙ 就是离 n! e 最近的整数。

对任意整数序列 pₖ，记 Rₖ = (k!, pₖ, rₖ)，dₖ = pₖ₊₁ − (k+1)pₖ。由已证的 `PiE.expFactorialNumerator_succ`，第三列满足 rₖ₊₁ = (k+1)rₖ + 1，故 Rₖ₊₁ − (k+1)Rₖ = (0,dₖ,1)。从末行开始作两次这样的行变换，得到 det(Rₙ,Rₙ₊₁,Rₙ₊₂) = n!(dₙ − dₙ₊₁)。因此三行满秩当且仅当 dₙ ≠ dₙ₊₁。

取 pₖ 为最接近 k!x 的整数。若从某个 N 起恒有 dₖ = d，则 pₖ − d rₖ 每一步都乘以 k+1。因此 (pₖ − d rₖ)/k! 从第 N 项起保持不变。另一方面，pₖ 与 k!x 相差至多 1/2，rₖ 与 k!e 的误差也有统一上界，故这个商的极限为 x − de。令 x = π 即得下式，其中右边是显式有理数。

$$
\pi-de=\frac{p_N-d r_N}{N!}.
$$

逆向推论也已验证。设 x − de = a/b，其中 a/b 为最简分数，b > 0，d 为整数。对每个 $n\ge\max(b,2|d|)$，b 整除 n!，所以 $z_n=n!a/b+d r_n$ 是整数。由指数余项界，

$$
|n!x-z_n|\le |d|\frac{n+2}{(n+1)^2}
\le \frac{n(n+2)}{2(n+1)^2}<\frac12.
$$

因此最近整数 pₙ 恰等于 zₙ，代入递推式即得 dₙ = d。取 x = π，这就刻画了 π − de 为有理数的情形。

要覆盖任意非零整数系数 b、c，令 $p_n(m)$ 为最接近 $n!m\pi$ 的整数。若 $a+b\pi+ce=0$，把整条关系乘以适当的符号，使 π 的系数为正，就得到 $m\pi-de\in\mathbb Z$，其中 $m=|b|>0$、$d\ne0$。反过来，若 $p_{n+1}(m)-(n+1)p_n(m)$ 最终恒等于非零整数 d，可将 $m\pi-de$ 写成正分母的分数 $u/v$，从而得到整系数关系 $-u+(vm)\pi-(vd)e=0$。因此，要排除全部混合一次关系，还需对每个正整数 m 排除这种稳定情形。

设 $m\pi-de=q\in\mathbb Q$，其中 m 为正整数、d 为整数，b 为 q 的最简正分母。Lean 已证明，对每个 $n\ge\max(b,2|d|)$，

$$
\operatorname{dist}(n!\pi,\mathbb Z)\ \ge\ \frac{|d|}{m(n+1)}.
$$

在这个范围内，$n!m\pi$ 的最近整数是 $n!q+d r_n$，两者的距离等于 $|d|(n!e-r_n)$。指数级数余项首项给出 $n!e-r_n\ge 1/(n+1)$。另一方面，把离 $n!\pi$ 最近的整数乘以 m，得到 $n!m\pi$ 的一个整数候选，故放大后的最近整数距离至多为原距离的 m 倍。

这样，任何混合一次关系都会给 $(n+1)\operatorname{dist}(n!\pi,\mathbb Z)$ 一个最终成立的正下界 $|d|/m$。若能为 π 构造一列趋于无穷的指标，使该量趋于零，就能排除全部混合一次关系。这一子列的存在性仍待证明。

### Gregory 截断和的限制

取 $S_K=4\sum_{j=0}^{K-1}(-1)^j/(2j+1)$，尝试选择 K 使 $z=n!S_K$ 是接近 $n!\pi$ 的整数。对 K ≥ 2，由 Bertrand 定理可取素数 $K<p<2K$。在分母 $1,3,\ldots,2K-1$ 中只有 p 本身是 p 的倍数，且 p 不整除 4。因此约分后 p 仍整除 $S_K$ 的分母。一旦 z 为整数，必有 $n\ge p>K$。[分母引理](PiE/GregoryDenominator.lean)

有限几何级数给出精确余项，其大小满足

$$
|\pi-S_K|=4\int_0^1\frac{t^{2K}}{1+t^2}\,dt\ \ge\ \frac{2}{2K+1}.
$$

合并两式，得到对所有 n ≥ 2 及所有使 $n!S_K$ 为整数的 K，都有 $(n+1)|n!\pi-n!S_K|>n!$。这排除了选取 $n!S_K$ 本身作为目标整数的构造。$n!\pi$ 到其他整数的距离仍可能很小。下一个小任务是用严格的 π 有理区间，确定 $2\le n\le100$ 中 $(n+1)\operatorname{dist}(n!\pi,\mathbb Z)$ 的最小值在哪一项取得，作为后续构造的有限检验。[余项与合并后的定理](PiE/Gregory.lean)

### 与阶乘分母有关的文献

OpenAI 的预印本《The irrationality exponent of π is 2》给出对一般有理逼近误差的下界。单凭无理性指数等于 2 推不出本项目需要的阶乘子列。一个检验例是 e，其无理性指数同样为 2，而指数级数的首个遗漏项和上面的余项界给出：当 n ≥ 2 时，$(n+1)\operatorname{dist}(n!e,\mathbb Z)$ 位于 $[1,1+1/(n+1)]$，故趋于 1。[OpenAI 预印本](https://github.com/openai/math/blob/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/paper.pdf) · [Zeilberger 与 Zudilin，第 1 节](https://doi.org/10.2140/moscow.2020.9.407)

Gregory V. Chudnovsky 与 Claude 合作的预印本把 OpenAI 的插值行列式方法推广到正有理数的对数。与本项目满秩问题最相关的是引理 6.2：作者利用乘法独立的有理数构造插值点，证明存在任意大的截断参数使矩阵有非零子式。要把这个步骤用于 $1,\pi,e$，还需要构造适合这三个数的插值点，并独立验证相应的满秩条件。[论文第 6 节与 Lean 声明](https://arxiv.org/html/2611.30820v1#S6)

## 本地构建

安装 elan 和 Git 后，在项目根目录运行以下命令。首次运行需要获取 Lean 和依赖，mathlib 的预编译缓存可以缩短构建时间。

```sh
lake exe cache get
lake build
```

`lean-toolchain` 固定 Lean 版本，`lake-manifest.json` 固定 mathlib 和传递依赖的提交。日常修改后运行 `lake build` 即可，也可以用 `lake env lean PiE.lean` 单独检查入口文件。

## 最终证明验收

完整证明应从 `PiE` 模块导出无附加假设的定理 `PiE.independent : PiE.Independent`。提交候选证明后运行：

```sh
./scripts/check-proof.sh
```

脚本先构建项目，再用原始数学命题检查该定理的类型，并检查它的传递公理依赖。当前运行会报告缺少 `PiE.independent`。日常构建可以在研究过程中保持通过。

AI 协作和交接约定见 [AGENTS.md](AGENTS.md)。
