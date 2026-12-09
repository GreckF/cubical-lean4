/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.HITs.S1.Base
import Cubical.HITs.PropositionalTruncation
import Cubical.Data.Int.Properties
import Cubical.Foundations.Univalence

/-!
# The loop space of the circle is the integers

The encode–decode proof of `ΩS1 ≃ Int` (agda/cubical `Cubical.HITs.S1.Base`):

* `helix : S1 → Type` is the universal cover, `Int` over `base` and `ua sucEquiv` over `loop`;
* `encode x p` transports `0` along `p` in `helix`; `winding = encode base` computes, e.g.
  `winding (loopP ∙ loopP)` reduces to `Int.pos 2` (by the Kan operations of `Glue` and of the
  formal composition in the universe);
* `decode` sends `n` to the `n`-th power `intLoop n` of the loop, and on `loop i` it is a
  composition whose faces are the squares `decodeSquare`;
* `decodeEncode` is path induction (no regularity is needed: `encode base refl` reduces to `0`);
  `windingIntLoop` is induction on `Int`, using `uaβ` along the loop.
-/

open Int

namespace Cubical

namespace S1

/-- The universal cover of the circle. -/
def helix : S1 → Type
  | .base => Int
  | .loop i => ua sucEquiv i

/-- Transport of `0` along a path from the base point. -/
def encode (x : S1) (p : base ≡ x) : helix x := coe (fun i => helix (p i)) i0 i1 (pos .zero)

/-- The winding number of a loop. -/
def winding (p : ΩS1) : Int := encode base p

/-- `n` loops. -/
def posLoop : Nat → ΩS1
  | .zero => refl base
  | .succ n => trans (posLoop n) loopP

/-- `-(n+1)` loops (the first inverse loop is composed with `refl`, to make `decodeSquare`
uniform). -/
def negLoop : Nat → ΩS1
  | .zero => trans (refl base) (sym loopP)
  | .succ n => trans (negLoop n) (sym loopP)

/-- The loop to the power `n`. -/
def intLoop : Int → ΩS1
  | .pos n => posLoop n
  | .negsuc n => negLoop n

/-- The square `PathP (fun i => x ≡ q i) (p ∙ q⁻¹) p`. -/
def transSymSquare {A : Type} {x a b : A} (p : x ≡ b) (q : a ≡ b) :
    PathP (fun i => x ≡ q i) (trans p (sym q)) p :=
  J' (fun _ q => PathP (fun i => x ≡ q i) (trans p (sym q)) p)
    (trans (cong (trans p) (symRefl b)) (sym (rUnit p))) q

/-- `intLoop (n - 1)` and `intLoop n` differ by the loop. -/
def decodeSquare : (n : Int) → PathP (fun i => base ≡ loop i) (intLoop (predInt n)) (intLoop n)
  | .pos .zero => transSymSquare (refl base) loopP
  | .pos (.succ n) => transFiller (posLoop n) loopP
  | .negsuc n => transSymSquare (negLoop n) loopP

/-- Decoding: an element of the fiber of the cover over `x` gives a path from `base` to `x`. -/
def decode : (x : S1) → helix x → base ≡ x
  | .base => intLoop
  | .loop i => fun y => fun j =>
    hcom i0 i1
      (fun k => [i = 0 ↦ intLoop (predSuc y k) j, i = 1 ↦ intLoop y j, j = 0 ↦ base, j = 1 ↦ loop i])
      (inS (decodeSquare (unglue y) i j))

def decodeEncode (x : S1) (p : base ≡ x) : decode x (encode x p) ≡ p :=
  J (fun x p => decode x (encode x p) ≡ p) (refl (refl base)) p

/-- Substitution along a composite path. -/
def substComposite {A : Type} (B : A → Type) {a b c : A} (p : a ≡ b) (q : b ≡ c) (x : B a) :
    coe (fun i => B (trans p q i)) i0 i1 x ≡
      coe (fun i => B (q i)) i0 i1 (coe (fun i => B (p i)) i0 i1 x) :=
  J (fun _ q => coe (fun i => B (trans p q i)) i0 i1 x ≡
      coe (fun i => B (q i)) i0 i1 (coe (fun i => B (p i)) i0 i1 x))
    (trans (cong (B := B b) (fun (r : a ≡ b) => coe (fun i => B (r i)) i0 i1 x) (sym (rUnit p)))
      (sym (fun k => coe (fun _ => B b) k i1 (coe (fun i => B (p i)) i0 i1 x)))) q

/-- Going once more around the loop adds one. -/
def windingLoop (p : ΩS1) : winding (trans p loopP) ≡ sucInt (winding p) :=
  trans (substComposite helix p loopP (pos .zero)) (uaβ sucEquiv (winding p))

def transSymLoopCancel (p : ΩS1) : trans (trans p (sym loopP)) loopP ≡ p :=
  trans (sym (assoc p (sym loopP) loopP)) (trans (cong (trans p) (lCancel loopP)) (sym (rUnit p)))

/-- Going once around the inverse loop subtracts one. -/
def windingSymLoop (p : ΩS1) : winding (trans p (sym loopP)) ≡ predInt (winding p) :=
  trans (sym (predSuc (winding (trans p (sym loopP)))))
    (cong predInt (trans (sym (windingLoop (trans p (sym loopP)))) (cong winding (transSymLoopCancel p))))

def windingPosLoop : (n : Nat) → winding (posLoop n) ≡ pos n
  | .zero => refl _
  | .succ n => trans (windingLoop (posLoop n)) (cong sucInt (windingPosLoop n))

def windingNegLoop : (n : Nat) → winding (negLoop n) ≡ negsuc n
  | .zero => windingSymLoop (refl base)
  | .succ n => trans (windingSymLoop (negLoop n)) (cong predInt (windingNegLoop n))

def windingIntLoop : (n : Int) → winding (intLoop n) ≡ n
  | .pos n => windingPosLoop n
  | .negsuc n => windingNegLoop n

def intLoopWinding (p : ΩS1) : intLoop (winding p) ≡ p := decodeEncode base p

/-- The loop space of the circle is isomorphic to the integers. -/
def ΩS1IsoInt : Iso ΩS1 Int := Iso.mk winding intLoop windingIntLoop intLoopWinding

/-- `ΩS1 ≃ Int`. -/
def ΩS1EquivInt : Equiv ΩS1 Int := isoToEquiv ΩS1IsoInt

/-- `ΩS1 ≡ Int`. -/
def ΩS1PathInt : ΩS1 ≡ Int := isoToPath ΩS1IsoInt

/-- The loop space of the circle is a set. -/
def isSetΩS1 : isSet ΩS1 :=
  isSetRetract winding intLoop intLoopWinding isSetInt

/-- The circle is connected: every point is merely equal to the base point. -/
def isConnectedS1 : (x : S1) → PropTrunc (base ≡ x) :=
  elim (B := fun x => PropTrunc (base ≡ x)) (.inc (refl base))
    (isPropToPathP (fun _ => PropTrunc.isPropPropTrunc) _ _)

/-- The circle is a groupoid. -/
def isGroupoidS1 : isGroupoid S1 :=
  fun x y => PropTrunc.elim (P := fun _ => isSet (x ≡ y)) (fun _ => isPropIsSet)
    (fun p => PropTrunc.elim (P := fun _ => isSet (x ≡ y)) (fun _ => isPropIsSet)
      (fun q => J (fun x _ => isSet (x ≡ y)) (J (fun y _ => isSet (base ≡ y)) isSetΩS1 q) p)
      (isConnectedS1 y))
    (isConnectedS1 x)

end S1

end Cubical
