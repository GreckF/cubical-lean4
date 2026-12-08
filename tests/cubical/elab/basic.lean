prelude
import Cubical.Prelude

/-! Ordinary declarations in cubical mode: no `Prop`, no code generation. -/

open Cubical

universe u v

#check (2 : Nat)
#reduce Nat.add 2 3
#reduce Nat.mul 3 4
#reduce List.length (List.cons 1 (List.cons 2 List.nil))
#reduce Bool.not Bool.true

structure Point (α : Type u) where
  x : α
  y : α

def Point.swap {α : Type u} (p : Point α) : Point α := ⟨p.y, p.x⟩

#reduce (Point.swap ⟨1, 2⟩ : Point Nat)

class Inhabit (α : Type u) where
  default : α

instance : Inhabit Nat := ⟨0⟩

def pick (α : Type u) [Inhabit α] : α := Inhabit.default

#reduce pick Nat

namespace Foo
variable {α : Type u}
abbrev twice (f : α → α) (a : α) : α := f (f a)
end Foo

#reduce Foo.twice Nat.succ 0
#check @Point.rec
#check @Point.casesOn
#check @Point.recOn
#print Point

-- `noConfusion` is over paths (noconfusion.lean); no `Prop`-based `injEq`
#check Point.noConfusion
#check Point.mk.injEq

-- `Prop` is rejected by the kernel
def bad : Type := Sort 0 → Nat
