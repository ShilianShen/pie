# π 与 e 的代数独立性

本项目用 Lean 4 和 mathlib 研究一个具体命题：对任意二元有理系数多项式 `P`，若 `P(π, e) = 0`，则 `P = 0`。其中 `e = Real.exp 1`。

## 证明进度

| Lean 声明 | 含义 | 状态 |
| --- | --- | --- |
| `PiE.Independent` | π 和 e 在 ℚ 上代数独立 | 已定义，待证明 |
| `PiE.independent_iff` | 上述命题等价于多项式判据 | 已证明 |
| `PiE.independent_iff_integer` | 原命题等价于对每个整系数二元多项式 P 证明 P(π, e) = 0 蕴含 P = 0 | 已证明 |
| `PiE.affine_relation_eq_zero_of_certificate` | 若整数近似矩阵有整数左逆，且每行的误差总和乘以系数上界小于 1，则范围内的整数关系只能是零关系 | 已证明 |
| `PiE.quadratic_relation_480` | 总次数至多 2、每个非常数项的整数系数绝对值至多 480、常数项为任意整数时，只有零多项式在 (π, e) 处取零 | 已证明 |
| `PiE.quadratic_box_has_root_1035` | 现有 π、e 区间的矩形内部，存在一个点，使某个非常数项系数绝对值最大为 1035 的非零整系数二次多项式取零 | 已证明 |
| `PiE.quadratic_1035_at_pi_exp_neg` | 上一行的具体多项式在 (π, e) 处严格小于零 | 已证明 |

原命题和等价判据在 [PiE.lean](PiE.lean)。有理系数多项式乘以系数的公共正分母后，在 (π, e) 处的取值是否为零保持不变；因此研究整数关系足以覆盖原命题。[二次多项式实例](PiE/Quadratic.lean) 使用[整数证书引理](PiE/IntegerCertificate.lean)，以精确有理数运算验证了六行各自的误差总和乘以 480 都小于 1。要证明原命题，仍需排除任意次数和任意系数高度的整数关系。

这组区间的精度有一个已验证的限制。取 π 区间的中点作为 x，多项式 P(x, y) = 5286 + 570x − 1035y + 855x² − 655xy − 962y² 在 e 区间下端点为正、上端点为负。由介值定理，矩形内部有零点。因此，仅凭 (π, e) 属于这个矩形，不能把统一排除范围从 480 提高到 1035。该零点的横坐标是所选的有理数中点。

为判定同一个 P 在实际点的符号，取 b = 2.71828182845904523536，u = 3.14159265358979323847。指数级数前 23 项之和给出 b ≤ e，原有的 π 上界给出 π ≤ u。分别比较两个变量可得 P(π, e) ≤ P(π, b) ≤ P(u, b) < 0。这里最后一步只涉及有理数。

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
