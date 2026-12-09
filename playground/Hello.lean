prelude
import Cubical

/-!
# Hello, cubical world

Open this file in VS Code (or Codespaces) and put the cursor after each `#reduce` / `example`.
Everything here is checked by the cubical kernel: no `Prop`, no axioms.

First time here? Install the **Lean 4** extension (`leanprover.lean4`) from the Extensions view.
When it offers to install elan (Lean's toolchain manager), accept. elan then reads `lean-toolchain`
in this folder and downloads the cubical toolchain (about 80 MB, once). When that finishes, run
"Lean 4: Restart Server" from the command palette if this file still shows no output.

第一次来？在扩展视图里安装 **Lean 4** 扩展（`leanprover.lean4`）。它提示安装 elan（Lean 的工具链
管理器）时点同意。elan 会读取这个文件夹里的 `lean-toolchain`，下载立方工具链（约 80 MB，只下载一次）。
下载完如果这个文件还没有输出，在命令面板里执行 “Lean 4: Restart Server”。
-/

open Cubical

-- A path is a function out of the interval `I`; its endpoints hold by computation.
def myRefl {A : Type} (a : A) : a ≡ a := fun _ => a

-- Function extensionality is just a lambda.
def myFunExt {A B : Type} {f g : A → B} (h : (x : A) → f x ≡ g x) : f ≡ g :=
  fun i x => h x i

-- A higher inductive type: the circle.
inductive Circle : Type where
  | base : Circle
  | loop (i : I) : Circle [ i = 0 ↦ base, i = 1 ↦ base ]

-- Functions out of it are defined by pattern matching; the `loop` clause must agree with
-- the `base` clause on the boundary (try replacing `p i` with something else and see the error).
def Circle.elim {A : Type} (b : A) (p : b ≡ b) : Circle → A
  | .base => b
  | .loop i => p i

-- Univalence computes: transporting along `ua not` flips the boolean.
example : transport notPath Bool.true ≡ Bool.false := refl _

-- The fundamental group of the circle is ℤ, and winding numbers compute.
#reduce S1.winding (trans S1.loopP S1.loopP)        -- Int.pos 2
#reduce S1.winding (sym S1.loopP)                   -- Int.negsuc Nat.zero  (that is, -1)

-- Course-of-values recursion on ordinary inductive types.
def fib : Nat → Nat
  | .zero => .zero
  | .succ .zero => .succ .zero
  | .succ (.succ n) => Nat.add (fib (.succ n)) (fib n)

#reduce fib 10                                       -- 55
