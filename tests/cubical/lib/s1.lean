prelude
import Cubical.HITs.S1.Properties
import Cubical.HITs.Susp

/-! Library tests for `Cubical.HITs.S1.Properties`: winding numbers compute (the universal cover
over compositions of loops reduces through `Glue` and the formal composition in the universe), and
`ΩS1 ≃ Int`. -/

open Cubical S1

#reduce winding loopP
#reduce winding (trans loopP loopP)
#reduce winding (intLoop (.pos 5))
#reduce winding (trans (trans loopP loopP) (trans loopP loopP))
#reduce winding (refl base)
#reduce winding (sym loopP)
#reduce winding (intLoop (.negsuc 2))
#reduce winding (trans loopP (sym loopP))
example : winding (trans loopP (trans loopP loopP)) ≡ Int.pos 3 := refl _
example : winding (intLoop (.negsuc 1)) ≡ Int.negsuc 1 := refl _
-- the equivalence
#reduce ΩS1EquivInt.toFun (trans loopP loopP)
example (n : Int) : winding (intLoop n) ≡ n := ΩS1IsoInt.rightInv n
example : isGroupoid S1 := isGroupoidS1
-- negative: the double loop does not wind once
example : winding (trans loopP loopP) ≡ Int.pos 1 := refl _
-- the degree of the doubling map and of the reflection
#reduce winding (cong double loopP)
#reduce winding (cong double (cong double loopP))
#reduce winding (cong flip loopP)
-- the round trip through `Susp Bool` changes the loop only up to a path, but its winding is 1
#reduce winding (cong (fun x => suspBoolToS1 (s1ToSuspBool x)) loopP)
