import Harness

/-!
Cubical kernel: generic and type-directed `coe` / `hcom` rules (DESIGN 2.4) for Pi, PathP, the
universe (coe only), structures (`Pair`, `Sig`), and non-indexed inductives (`N`, `L`). Reducts are
re-checked by the kernel (`expectReductWellTyped`).
-/

open Lean CubicalTest

def n : Expr := hoasVar "n"
def f : Expr := hoasVar "f"
def x : Expr := hoasVar "x"
def i : Expr := hoasVar "i"
def j : Expr := hoasVar "j"
def q : Expr := hoasVar "q"
def P : Expr := hoasVar "P"
def w : Expr := hoasVar "w"
def c : Expr := hoasVar "c"
def q2 : Expr := hoasVar "q2"

def LN := L N
def one' := ns nz
def cons1 := lcons N nz (lnil N)

/-- `n : N, f : N → N, x : Pair N N, i j : I, q : PathP (fun _ => Type) N N, P : N → Type, w : P z,
    q2 : PathP (fun _ => L N) cons1 cons1` -/
def ctx : LocalContext := mkLCtx [("n", N), ("f", arrow N N), ("x", Pair N N), ("i", I), ("j", I),
  ("q", PathP l1 (cline typ) N N), ("P", arrow N typ), ("w", mkApp P nz),
  ("q2", PathP l0 (cline LN) cons1 cons1)]

def reflz : Expr := plam l0 (cline N) (lam "k" I fun _ => nz)
def absurdTube (A : Expr) : Expr := lam "i'" I fun _ => absurd l0 (cpart fbot A)

def main : IO Unit := do
  let env ← stdEnv
  -- generic rules
  expectDefEq "coe r r" env ctx (coe l0 (cline N) i i n) n
  expectDefEq "coe along a line with r = r after substitution" env ctx
    (mkApp (lam "k" I fun k => coe l0 (cline N) k i0 n) i0) n
  expectDefEq "hcom r r" env ctx (hcom l0 N i i (feq j i0) (lam "i'" I fun _ => cpart (feq j i0) n) (inS l0 N (feq j i0) n)) n
  expectDefEq "hcom top" env ctx (hcom l0 N i0 i1 ftop (lam "i'" I fun _ => cpart ftop one') (inS l0 N ftop one')) one'
  -- universe
  expectDefEq "coe in Type" env ctx (coe l1 (cline typ) i0 i1 N) N
  -- N
  expectDefEq "coe N: constructors" env ctx (coe l0 (cline N) i0 i1 (ns (ns nz))) (ns (ns nz))
  expectNotDefEq "coe N: no regularity on neutrals" env ctx (coe l0 (cline N) i0 i1 n) n
  expectReductWellTyped "coe N: reduct" env ctx (coe l0 (cline N) i0 i1 (ns n))
  -- Pi
  expectDefEq "coe Pi: computes" env ctx (mkApp (coe l0 (cline (arrow N N)) i0 i1 (lam "m" N fun m => ns m)) nz) one'
  expectReductWellTyped "coe Pi: reduct" env ctx (coe l0 (cline (arrow N N)) i0 i1 f)
  expectReductWellTyped "coe Pi (dependent, varying): reduct" env ctx
    (coe l0 (lam "k" I fun k => pi "y" (papp l1 (cline typ) N N q k) fun _ => L (papp l1 (cline typ) N N q k)) i0 i1
      (lam "y" N fun y => lcons N y (lnil N)))
  expectDefEq "hcom Pi: pointwise" env ctx
    (mkApp (hcom l0 (arrow N N) i0 i1 fbot (absurdTube (arrow N N)) (inS l0 (arrow N N) fbot (lam "m" N fun m => ns m))) nz)
    one'
  expectReductWellTyped "hcom Pi: reduct" env ctx
    (hcom l0 (arrow N N) i0 i1 (feq j i0) (lam "i'" I fun _ => cpart (feq j i0) f) (inS l0 (arrow N N) (feq j i0) f))
  -- PathP
  let pz := PathP l0 (cline N) nz nz
  expectDefEq "coe PathP: computes" env ctx (papp l0 (cline N) nz nz (coe l0 (cline pz) i0 i1 reflz) j) nz
  expectReductWellTyped "coe PathP: reduct" env ctx (coe l0 (cline pz) i0 i1 reflz)
  expectDefEq "hcom PathP: computes" env ctx
    (papp l0 (cline N) nz nz (hcom l0 pz i0 i1 fbot (absurdTube pz) (inS l0 pz fbot reflz)) j) nz
  expectReductWellTyped "hcom PathP: reduct" env ctx
    (hcom l0 pz i0 i1 (feq i i1) (lam "i'" I fun _ => cpart (feq i i1) reflz) (inS l0 pz (feq i i1) reflz))
  -- structures
  let pr := Pair N N
  expectDefEq "coe Pair: constructor" env ctx (coe l0 (cline pr) i0 i1 (pmk N N nz one')) (pmk N N nz one')
  expectDefEq "coe Pair: projection of neutral" env ctx
    (.proj `Pair 0 (coe l0 (cline pr) i0 i1 x)) (coe l0 (cline N) i0 i1 (.proj `Pair 0 x))
  expectReductWellTyped "coe Pair: reduct" env ctx (coe l0 (cline pr) i0 i1 x)
  let sg := Sig N P
  expectDefEq "coe Sig: first field" env ctx (.proj `Sig 0 (coe l0 (cline sg) i0 i1 (smk N P nz w))) nz
  expectReductWellTyped "coe Sig: reduct (dependent field)" env ctx (coe l0 (cline sg) i0 i1 (smk N P nz w))
  expectDefEq "hcom Pair" env ctx (hcom l0 pr i0 i1 fbot (absurdTube pr) (inS l0 pr fbot (pmk N N nz one')))
    (pmk N N nz one')
  expectReductWellTyped "hcom Pair: reduct" env ctx
    (hcom l0 pr i0 i1 (feq j i0) (lam "i'" I fun _ => cpart (feq j i0) x) (inS l0 pr (feq j i0) x))
  expectReductWellTyped "hcom Sig: reduct (dependent field)" env ctx
    (hcom l0 sg i0 i1 fbot (absurdTube sg) (inS l0 sg fbot (smk N P nz w)))
  -- L with a varying parameter
  let qAt (r : Expr) := papp l1 (cline typ) N N q r
  let lineL := lam "k" I fun k => L (qAt k)
  expectDefEq "coe L: pushes through cons" env ctx (coe l0 lineL i0 i1 cons1)
    (lcons N (coe l0 (lam "k" I fun k => qAt k) i0 i1 nz) (lnil N))
  expectReductWellTyped "coe L: reduct" env ctx (coe l0 lineL i0 i1 cons1)
  -- hcom in non-indexed inductives
  let tubeL := lam "i'" I fun _ => cpart (feq j i0) cons1
  expectDefEq "hcom L: same constructor" env ctx (hcom l0 LN i0 i1 (feq j i0) tubeL (inS l0 LN (feq j i0) cons1)) cons1
  expectReductWellTyped "hcom L: reduct" env ctx (hcom l0 LN i0 i1 (feq j i0) tubeL (inS l0 LN (feq j i0) cons1))
  let bd := for' (feq j i0) (feq j i1)
  let tubeN := lam "i'" I fun _ => sys l0 (feq j i0) (feq j i1) (cpart bd N) (cpart (feq j i0) one') (cpart (feq j i1) one')
  expectDefEq "hcom N: two clauses" env ctx (hcom l0 N i0 i1 bd tubeN (inS l0 N bd one')) one'
  expectReductWellTyped "hcom N: two clauses reduct" env ctx (hcom l0 N i0 i1 bd tubeN (inS l0 N bd one'))
  let tubeQ := lam "i'" I fun k => cpart (feq j i0) (papp l0 (cline LN) cons1 cons1 q2 k)
  expectWhnfHead "hcom L: stuck on a neutral tube" env ctx
    (hcom l0 LN i0 i1 (feq j i0) tubeQ (inS l0 LN (feq j i0) cons1)) ``Cubical.hcom
  expectWhnfHead "hcom Type: stuck (no Glue yet)" env ctx
    (hcom l1 typ i0 i1 fbot (lam "i'" I fun _ => absurd l1 (cpart fbot typ)) (inS l1 typ fbot N)) ``Cubical.hcom
  -- recursors (motives live in `Type u`)
  let _ ← expectOk "recursor N.rec.{0} into Type" env
    (mkDefn `recType (arrow N N)
      (mkApp3 (cst `N.rec [l0]) (lam "m'" N fun _ => N) nz (lam "m2" N fun _ => lam "ih" N fun ih => ns ih)))
  expectDefEq "recursor computes" env ctx
    (mkApp4 (cst `N.rec [l0]) (lam "m'" N fun _ => N) nz (lam "m2" N fun _ => lam "ih" N fun ih => ns ih) (ns nz))
    (ns nz)
  summary

#eval main
