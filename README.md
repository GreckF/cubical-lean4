# Cubical Lean

[English](#english) · [中文](#中文)

> [!WARNING]
> **Disclaimer.** This is a pure vibe project made for fun. Please do not take it seriously in any
> way. The author does not endorse irresponsible vibe coding in this field. This project is for
> entertainment only.
>
> **免责声明：** 本项目为娱乐目的的纯 vibe 项目，请不要以任何方式认真看待。本人并不赞成在这个领域的不负责任 vibe coding。本项目仅供娱乐。

[![Open in GitHub Codespaces](https://github.com/codespaces/badge.svg)](https://codespaces.new/GreckF/cubical-lean4/tree/main?quickstart=1)

---

## English

### What is this?

A fork of [Lean 4](https://github.com/leanprover/lean4) whose kernel and elaborator speak
**Cartesian cubical type theory** (in the style of Angiuli–Brunerie–Coquand–Favonia–Harper–Licata).
Equality is paths, univalence is a theorem that *computes*, and higher inductive types are
first-class citizens. To keep things honest, `Prop` and the classical axioms are gone entirely —
no UIP to fight against.

The compiler itself is still ordinary Lean (it is built by Lean's usual bootstrap, `Prop` and
all). Only the *language you write in* changes, and only in files that opt in.

What you get:

- An interval `I` (`i0`, `i1`, variables — no `∧`, `∨` or `~`, this is the Cartesian flavour),
  cofibrations (`i = 0`, `i = j`, `∧`, `∨`, `∀`), partial elements, systems, `Sub` types.
- `PathP`, `coe r s` and `hcom r s` with computation rules for Π, paths, structures, inductive
  types, HITs, indexed families, `Glue` and the universe.
- Higher inductive types checked à la Kaposi–Kovács, with kernel-generated `T.hcom` and (for
  indexed families) `T.transpX` so that things keep computing.
- Pattern matching — `match` and top-level equations — on HITs and indexed families, compiled to
  eliminators. Path-based `noConfusion` and index unification.
- A small standard library in `cubical/`: path algebra, h-levels, equivalences, univalence, Nat,
  Int, Bool, lists, vectors, the circle with **ΩS¹ ≃ ℤ**, suspensions, the torus, truncations,
  set quotients, pushouts…

### Try it in the browser

Click the **Open in GitHub Codespaces** button above. You get a VS Code in the browser with just the
`playground` folder open. Then:

1. Install the **Lean 4** extension (`leanprover.lean4`) from the Extensions view, if it isn't there already.
2. Open `Hello.lean`. When the extension offers to install elan (Lean's toolchain manager), accept.
3. elan reads `lean-toolchain` and downloads the cubical toolchain, library included (about 80 MB,
   once). If `Hello.lean` still shows nothing afterwards, run "Lean 4: Restart Server" from the
   command palette.

### Install with elan

On Linux x86_64 you can skip all the building: put `GreckF/cubical-lean4:cubical-v2.1` in a file called `lean-toolchain`, and [elan](https://github.com/leanprover/elan) downloads the toolchain, cubical library included, the first time you run `lean` or open the folder in VS Code. Details are in [doc/cubical/INSTALL.md](doc/cubical/INSTALL.md).

### Build it yourself

The full guide — including a ~2-minute install of the prebuilt toolchain on Linux x86_64, editor setup and troubleshooting — is in [doc/cubical/INSTALL.md](doc/cubical/INSTALL.md). The short version:

You need `cmake`, a C/C++ compiler, `libgmp-dev` and `libuv1-dev`. Grab a coffee — the first build
compiles Lean twice (stage0, then stage1) and takes a few hours on a laptop.

```bash
git clone https://github.com/GreckF/cubical-lean4.git
```

```bash
cd lean4 && cmake --preset release
```

```bash
make -j$(nproc) -C build/release
```

```bash
cubical/build.sh
```

`cubical/build.sh` builds the library into `cubical/build/lib` (incrementally, in import order).
To check a file:

```bash
LEAN_PATH=cubical/build/lib build/release/stage1/bin/lean playground/Hello.lean
```

To make your own file importable by others, add `-o MyFile.olean`. If you use elan, the repository's
`lean-toolchain` already points at `build/release/stage1`, so the VS Code extension picks it up;
set `LEAN_PATH` as above before starting VS Code.

### Your first cubical file

```lean
prelude
import Cubical

open Cubical

inductive Circle : Type where
  | base : Circle
  | loop (i : I) : Circle [ i = 0 ↦ base, i = 1 ↦ base ]

def Circle.elim {A : Type} (b : A) (p : b ≡ b) : Circle → A
  | .base => b
  | .loop i => p i

example : transport notPath Bool.true ≡ Bool.false := refl _   -- univalence computes

#reduce S1.winding (trans S1.loopP S1.loopP)                    -- Int.pos 2
```

### House rules

Things that work differently from regular Lean. Most of these are on purpose.

1. **Every file starts with `prelude` and imports the cubical library** (`import Cubical`, or
   a part of it like `import Cubical.Foundations.Path`). Never import `Init`/`Std`/Mathlib — they
   are full of `Prop` and the kernel would (rightly) refuse to mix them in.
2. **There is no `Prop`.** Write `Type u` instead of `Sort u`; "propositions" are types `A` with
   `isProp A`. Logic is type-valued: `Empty`, `Not A := A → Empty`, `Dec A`, sums and sigmas.
3. **No axioms, no `theorem`.** The kernel rejects `axiom` and `theorem`; use `def`. The only
   axioms you will see in `#print axioms` are the kernel's own primitives (`Cubical.I`, `hcom`, …).
4. **No `Quot`, no classical logic.** Quotients are the HIT `SetQuot`. Excluded middle is not
   available (and for arbitrary types it would even contradict univalence).
5. **Equality is paths.** `a ≡ b` is `Path A a b`. A path is written `fun i => …` and applied as
   `p i`. Use `refl`, `sym`, `trans`, `ap`/`cong`, `funExt`, `transport`, `J`, `ua`.
6. **No regularity.** `transport` along `refl` is *not* the identity on the nose — only up to a
   path (`transportRefl`). Same for `J` on `refl` (`JRefl`). This is the price of the Cartesian
   interval; expect some results to be stuck terms that are equal to what you want by a path.
7. **Higher inductive types** list their path constructors after the points they mention:
   `| loop (i : I) : S1 [ i = 0 ↦ base, i = 1 ↦ base ]` or simply `| loop : base ≡ base`.
8. **Pattern matching on a HIT** needs a clause per constructor, and a path clause must agree with
   the point clauses on its boundary — the error message tells you which face disagrees. You never
   write clauses for `T.hcom` or `T.transpX`; the recursor handles them.
9. **Recursion must be structural.** Course-of-values recursion works for ordinary inductive types
   (`fib` is fine), but on HITs only primitive recursion is supported. No `termination_by`, no
   well-founded recursion.
10. **No `noConfusion` for HITs.** Constructors of a HIT may well be equal (`north ≡ south` in a
    suspension!), so injectivity and disjointness are only generated for ordinary types.
11. **No code generation.** You cannot `#eval` or compile to an executable. Evaluate with
    `#reduce`, or state results as `example : … ≡ … := refl _`.
12. **No tactics to speak of.** `simp`, `omega`, `decide`, `rfl` and friends all live in `Prop`.
    Proofs are terms and pattern matches. (It is surprisingly pleasant.)
13. **No custom notation yet.** `notation`/`syntax` currently need `Init`, so the library writes
    `Nat.add`, `PropTrunc A`, `trans p q` instead of `+`, `∥A∥₁`, `p ∙ q`.

### Known rough edges

- A system passed as an argument needs parentheses: `f ([ i = 0 ↦ x ])`.
- `let` can't bind interval-valued functions or wrap a path lambda; use a top-level `def`.
- `hcom` sometimes wants its implicit arguments spelled out, e.g. `(A := …)`.
- Kan operations are not heavily optimised; restricted conversion checks start from cold caches.

### Where things live

| Path | What |
|---|---|
| `doc/cubical/DESIGN.md` | The design: primitives, rules, HIT representation, pattern matching |
| `src/kernel/cubical*.cpp` | Kernel: cofibrations, restrictions, Kan operations, HITs, Glue |
| `src/Lean/Elab/Cubical`, `src/Lean/Meta/Cubical` | Elaborator support |
| `cubical/Cubical/` | The library (`Foundations`, `Data`, `HITs`) |
| `tests/cubical/` | Tests — run them with `tests/cubical/run.sh` |
| `playground/` | A place to play |

### Credits

Built on top of [Lean 4](https://github.com/leanprover/lean4) (Apache 2.0, see `LICENSE`). The
theory comes from the work of Angiuli, Brunerie, Coquand, Favonia, Harper and Licata (Cartesian
cubical type theory), Cavallo and Harper (HITs in cubical computational type theory), Kaposi and
Kovács (HIIT signatures), Vezzosi, Mörtberg and Abel (Cubical Agda), and Giménez and
Goguen–McBride–McKinna (eliminating pattern matching). The library is modelled on
[agda/cubical](https://github.com/agda/cubical). All mistakes are ours.

---

## 中文

### 这是什么？

这是 [Lean 4](https://github.com/leanprover/lean4) 的一个分支，它的内核和 elaborator 改成了
**Cartesian 立方类型论**（ABCFHL 那一派）。在这里，相等就是路径，univalence 是一个**能计算**的定理，
高阶归纳类型（HIT）是一等公民。为了不被 UIP 困扰，我们把 `Prop` 和所有经典公理整个删掉了。

编译器本身仍然是普通的 Lean（照常自举，内部照样用 `Prop`）。变的只是**你写的那门语言**，而且只在主动选择进入立方模式的文件里生效。

你能得到：

- 区间 `I`（`i0`、`i1` 和变量；Cartesian 版本没有 `∧`、`∨`、`~`），cofibration（`i = 0`、`i = j`、`∧`、`∨`、`∀`），partial 元素、system 和 `Sub` 类型。
- `PathP`、`coe r s`、`hcom r s`，在 Π、路径、结构体、归纳类型、HIT、indexed 类型族、`Glue` 和宇宙上都有计算规则。
- 按 Kaposi–Kovács 检查签名的 HIT，内核自动生成 `T.hcom`，indexed 类型族还会生成 `T.transpX`，保证能一直算下去。
- 在 HIT 和 indexed 类型族上的模式匹配（`match` 和顶层等式定义都支持），编译成消去子；基于路径的 `noConfusion` 和索引统一。
- `cubical/` 里的一个小标准库：路径代数、h-level、等价、univalence、自然数、整数、布尔、列表、向量、带 **ΩS¹ ≃ ℤ** 的圆、suspension、环面、截断、集合商、pushout……

### 在浏览器里试试

点上面的 **Open in GitHub Codespaces** 按钮，会得到一个浏览器里的 VS Code，里面只打开了 `playground` 文件夹。然后：

1. 如果还没有 **Lean 4** 扩展（`leanprover.lean4`），在扩展视图里装上它。
2. 打开 `Hello.lean`。扩展提示安装 elan（Lean 的工具链管理器）时，点同意。
3. elan 会读取 `lean-toolchain`，下载立方工具链，标准库也在里面（约 80 MB，只下载一次）。下载完如果 `Hello.lean` 还没有输出，在命令面板里执行 “Lean 4: Restart Server”。

### 用 elan 安装

在 Linux x86_64 上可以完全不用编译：建一个名叫 `lean-toolchain` 的文件，内容写 `GreckF/cubical-lean4:cubical-v2.1`。第一次运行 `lean` 或者用 VS Code 打开这个文件夹时，[elan](https://github.com/leanprover/elan) 会自动下载工具链，立方标准库也在里面。详见 [doc/cubical/INSTALL.md](doc/cubical/INSTALL.md#中文)。

### 自己编译

完整的安装指南（包括 Linux x86_64 上约 2 分钟装好预编译工具链的方法、编辑器设置和常见问题）在 [doc/cubical/INSTALL.md](doc/cubical/INSTALL.md#中文)。简短版：

需要 `cmake`、C/C++ 编译器、`libgmp-dev` 和 `libuv1-dev`。泡杯茶吧：第一次构建要把 Lean 编两遍（stage0 再 stage1），在笔记本上要好几个小时。

```bash
git clone https://github.com/GreckF/cubical-lean4.git
```

```bash
cd lean4 && cmake --preset release
```

```bash
make -j$(nproc) -C build/release
```

```bash
cubical/build.sh
```

`cubical/build.sh` 会把标准库编译到 `cubical/build/lib`（按 import 顺序、增量编译）。检查一个文件：

```bash
LEAN_PATH=cubical/build/lib build/release/stage1/bin/lean playground/Hello.lean
```

想让自己的文件被别人 `import`，加上 `-o MyFile.olean` 就行。如果你用 elan，仓库里的 `lean-toolchain` 已经指向 `build/release/stage1`，VS Code 插件会自动用它；启动 VS Code 之前像上面那样设好 `LEAN_PATH`。

### 第一个立方文件

```lean
prelude
import Cubical

open Cubical

inductive Circle : Type where
  | base : Circle
  | loop (i : I) : Circle [ i = 0 ↦ base, i = 1 ↦ base ]

def Circle.elim {A : Type} (b : A) (p : b ≡ b) : Circle → A
  | .base => b
  | .loop i => p i

example : transport notPath Bool.true ≡ Bool.false := refl _   -- univalence 会计算

#reduce S1.winding (trans S1.loopP S1.loopP)                    -- Int.pos 2
```

### 规矩

下面是和普通 Lean 不一样的地方，大多是故意的。

1. **每个文件都以 `prelude` 开头，并导入立方库**（`import Cubical`，或者其中一部分，比如 `import Cubical.Foundations.Path`）。不要导入 `Init`、`Std`、Mathlib：它们满是 `Prop`，内核会（理所当然地）拒绝混用。
2. **没有 `Prop`。** 用 `Type u` 代替 `Sort u`；“命题”就是满足 `isProp A` 的类型 `A`。逻辑都在 `Type` 里：`Empty`、`Not A := A → Empty`、`Dec A`、和类型与 Σ 类型。
3. **没有公理，没有 `theorem`。** 内核拒绝 `axiom` 和 `theorem`，请用 `def`。`#print axioms` 里你只会看到内核自己的原语（`Cubical.I`、`hcom` 等）。
4. **没有 `Quot`，没有经典逻辑。** 商类型用 HIT `SetQuot`。排中律不可用（对任意类型的排中律甚至和 univalence 矛盾）。
5. **相等就是路径。** `a ≡ b` 就是 `Path A a b`。路径写成 `fun i => …`，用 `p i` 来应用。常用的有 `refl`、`sym`、`trans`、`ap`/`cong`、`funExt`、`transport`、`J`、`ua`。
6. **没有 regularity。** 沿 `refl` 做 `transport` **不是**严格的恒等，只是通过一条路径相等（`transportRefl`）；`J` 作用在 `refl` 上也一样（`JRefl`）。这是 Cartesian 区间的代价：有些结果会是卡住的项，它们和你想要的东西之间只隔着一条路径。
7. **HIT 的路径构造子要写在它提到的点构造子后面**：`| loop (i : I) : S1 [ i = 0 ↦ base, i = 1 ↦ base ]`，或者直接 `| loop : base ≡ base`。
8. **在 HIT 上模式匹配**，每个构造子都要有一个分支，而且路径分支在边界上必须和点分支一致；出错时报错信息会告诉你是哪个面对不上。你永远不需要为 `T.hcom` 或 `T.transpX` 写分支，递推子会处理它们。
9. **递归必须是结构递归。** 普通归纳类型上支持 course-of-values 递归（写 `fib` 没问题），HIT 上只支持原始递归。没有 `termination_by`，也没有良基递归。
10. **HIT 没有 `noConfusion`。** HIT 的构造子完全可能相等（suspension 里就有 `north ≡ south`！），所以单射和不相交只为普通类型生成。
11. **没有代码生成。** 不能 `#eval`，也不能编译成可执行文件。用 `#reduce` 求值，或者写成 `example : … ≡ … := refl _`。
12. **基本没有 tactic。** `simp`、`omega`、`decide`、`rfl` 这些都活在 `Prop` 里。证明就是项和模式匹配。（其实还挺舒服的。）
13. **暂时不能自定义记号。** `notation`/`syntax` 目前依赖 `Init`，所以库里写的是 `Nat.add`、`PropTrunc A`、`trans p q`，而不是 `+`、`∥A∥₁`、`p ∙ q`。

### 已知的毛刺

- system 作为参数传入时要加括号：`f ([ i = 0 ↦ x ])`。
- `let` 不能绑定取值在区间上的函数，也不能包住路径 lambda；请写成顶层 `def`。
- `hcom` 有时要显式写出隐式参数，比如 `(A := …)`。
- Kan 操作没怎么优化；在约束下判断定义相等时，每次都从空缓存开始。

### 东西都在哪

| 路径 | 内容 |
|---|---|
| `doc/cubical/DESIGN.md` | 设计文档：原语、规则、HIT 的表示、模式匹配 |
| `src/kernel/cubical*.cpp` | 内核：cofibration、约束、Kan 操作、HIT、Glue |
| `src/Lean/Elab/Cubical`、`src/Lean/Meta/Cubical` | elaborator 支持 |
| `cubical/Cubical/` | 标准库（`Foundations`、`Data`、`HITs`） |
| `tests/cubical/` | 测试，用 `tests/cubical/run.sh` 运行 |
| `playground/` | 随便玩的地方 |

### 致谢

本项目建立在 [Lean 4](https://github.com/leanprover/lean4) 之上（Apache 2.0，见 `LICENSE`）。理论来自 Angiuli、Brunerie、Coquand、Favonia、Harper、Licata（Cartesian 立方类型论），Cavallo 与 Harper（立方计算类型论中的 HIT），Kaposi 与 Kovács（HIIT 签名），Vezzosi、Mörtberg 与 Abel（Cubical Agda），以及 Giménez 和 Goguen–McBride–McKinna（消解模式匹配）的工作。标准库参照了 [agda/cubical](https://github.com/agda/cubical)。所有错误都归我们自己。
