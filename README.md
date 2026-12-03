# π 与 e 的代数独立性

本项目用 Lean 4 和 mathlib 研究一个具体命题：对任意二元有理系数多项式 `P`，若 `P(π, e) = 0`，则 `P = 0`。其中 `e = Real.exp 1`。

## 证明进度

| Lean 声明 | 含义 | 状态 |
| --- | --- | --- |
| `PiE.Independent` | π 和 e 在 ℚ 上代数独立 | 已定义，待证明 |
| `PiE.independent_iff` | 上述命题等价于多项式判据 | 已证明 |
| `PiE.affine_relation_eq_zero_of_certificate` | 若整数近似矩阵有整数左逆，且每行的误差总和乘以系数上界小于 1，则范围内的整数关系只能是零关系 | 已证明 |

原命题和等价判据在 [PiE.lean](PiE.lean)。[整数证书引理](PiE/IntegerCertificate.lean) 已通过 Lean 检查。[二次多项式实例](PiE/Quadratic.lean) 中的有理数区间已能用于该引理，Lean 也接受了矩阵左逆和首列非负的证明。`lake build` 目前停在最后一个条件：对六行分别证明误差总和乘以 480 小于 1。原命题仍待证明。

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
