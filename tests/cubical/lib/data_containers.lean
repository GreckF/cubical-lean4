prelude
import Cubical.Data

/-! Library tests for `Cubical.Data`: `Option`, `List`, `Fin`, `Vec` (operations compute, laws,
decidable equality, sets). -/

open Cubical

def l123 : List Nat := .cons 1 (.cons 2 (.cons 3 .nil))

#reduce List.reverse l123
#reduce List.length (List.append l123 l123)
#reduce List.sum l123
#reduce List.get? l123 1
#reduce List.filter (fun n => Nat.isEven n) l123
#reduce List.zip l123 (List.map Nat.isEven l123)
#reduce (discreteList discreteNat l123 l123).toBool
#reduce (discreteList discreteNat l123 (List.reverse l123)).toBool
#reduce List.reverse_reverse l123

example : isSet (List Nat) := isSetList isSetNat
example (l : List Nat) : List.reverse (List.reverse l) ≡ l := List.reverse_reverse l

/-! `Option` -/

#reduce Option.map Nat.succ (Option.some 2)
#reduce (discreteOption discreteNat (Option.some 2) Option.none).toBool
example : isSet (Option Bool) := isSetOption isSetBool
#reduce Option.encode (Option.some 3) (Option.some 3) (refl _)

/-! `Fin` and `Vec` -/

#reduce Fin.toNat (Fin.last 4)
#reduce Fin.toNat (Fin.ofLt 2 5 (Nat.succ_le_succ (Nat.le_add_left 2 2)))
#reduce (discreteFin (Fin.succ (Fin.zero (n := 2))) (Fin.succ Fin.zero)).toBool
#reduce (discreteFin (Fin.succ (Fin.zero (n := 2))) Fin.zero).toBool
example : isSet (Fin 3) := isSetFin

def v3 : Vec Nat 3 := Vec.cons 1 (Vec.cons 2 (Vec.cons 3 Vec.nil))

#reduce Vec.lookup v3 (Fin.succ (Fin.succ Fin.zero))
#reduce Vec.toList (Vec.map Nat.succ v3)
#reduce Vec.toList (Vec.append v3 v3)
#reduce Vec.toList (Vec.tabulate (fun (i : Fin 4) => Fin.toNat i))
#reduce Vec.head (Vec.tail v3)
#reduce Vec.eta v3
example (f : Fin 3 → Nat) : Vec.lookup (Vec.tabulate f) ≡ f := (Vec.finIso).rightInv f

/-! Negative test -/

example : Vec.lookup v3 Fin.zero ≡ 2 := refl _
