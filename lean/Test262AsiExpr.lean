import Test262AsiBoundary
import Test262Assert
import Test262CompoundNumbers
import NumberOrder

/-!
Expressions over ordinary mutable var bindings. Only numeric operations
enter the arithmetic branch. Strict equality and Number rounding share
the harness and binary64 models. Missing names never create globals.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Asi
open Values
open JsProof.Test262.Runtime (Token Lexeme)

abbrev Scope := List (String × Datum)

def get (x : String) : Scope → Option Datum
  | [] => none
  | (y,v)::tail => if x = y then some v else get x tail

def put (x : String) (v : Datum) : Scope → Option Scope
  | [] => none
  | (y,u)::tail => if x = y then some ((x,v)::tail) else ((y,u) :: ·) <$> put x v tail

theorem stored {x v s t} (written : put x v s = some t) : get x t = some v := by
  induction s generalizing t with
  | nil => cases written
  | cons a rest ih =>
    obtain ⟨y,u⟩ := a
    rw [put] at written
    split at written
    · cases written; simp [get]
    · next different =>
      cases tail : put x v rest with
      | none => rw [tail] at written; cases written
      | some more =>
        rw [tail] at written
        cases written
        rw [get,ite_eq_right different]
        exact ih tail

theorem other {x v s t y} (written : put x v s = some t) (ne : y ≠ x) : get y t = get y s := by
  induction s generalizing t with
  | nil => cases written
  | cons a rest ih =>
    obtain ⟨k,u⟩ := a
    rw [put] at written
    split at written
    · next same =>
      subst k
      cases written
      simp [get,ne]
    · cases tail : put x v rest with
      | none => rw [tail] at written; cases written
      | some more =>
        rw [tail] at written
        cases written
        simp only [get,ih tail]

inductive Op where
  | add | mul | same | different | bitAnd | le
  deriving Lean.ToExpr

inductive Expr where
  | num (n : Nat)
  | bool (value : Bool)
  | undef
  | name (x : String)
  | write (x : String) (rhs : Expr)
  | update (x : String) (dec post : Bool)
  | signed (minus : Bool) (arg : Expr)
  | binary (op : Op) (left right : Expr)
  | both (left right : Expr)
  deriving Lean.ToExpr

open Compound.ArithmeticNumber (sum product)

def apply : Op → Datum → Datum → Option Datum
  | .same,l,r => some (.flag (Harness.strict l r))
  | .different,l,r => some (.flag (!Harness.strict l r))
  | .le,.number x,.number y => some (.flag (x.le y))
  | .add,.number x,.number y => Datum.number <$> sum x y
  | .mul,.number x,.number y => Datum.number <$> product x y
  | .bitAnd,.flag x,.flag y => some (.number (.ofNat (if x && y then 1 else 0)))
  | _,_,_ => none

def delta (dec : Bool) : Number :=
  if dec then (Number.ofNat 1).negate else .ofNat 1

def Eval (α : Type) := Scope → Option (α × Scope)

def Expr.eval : Expr → Eval Datum
  | .num n,s => some (.number (.ofNat n),s)
  | .bool b,s => some (.flag b,s)
  | .undef,s => some (.undef,s)
  | .name x,s => do return (← get x s,s)
  | .write x e,s => do
    let (v,t) ← e.eval s
    return (v,← put x v t)
  | .update x dec post,s => do
    let .number n ← get x s | none
    let y ← sum n (delta dec)
    return (.number (if post then n else y),← put x (.number y) s)
  | .signed minus e,s => do
    let (.number n,t) ← e.eval s | none
    return (.number (if minus then n.negate else n),t)
  | .binary op l r,s => do
    let (a,t) ← l.eval s
    let (b,u) ← r.eval t
    return (← apply op a b,u)
  | .both l r,s => do
    let (a,t) ← l.eval s
    if a.truth then r.eval t else return (a,t)

theorem increment {x dec post s n y t} (read : get x s = some (.number n))
    (computed : sum n (delta dec) = some y) (wrote : put x (.number y) s = some t) :
    (Expr.update x dec post).eval s = some (.number (if post then n else y),t) ∧
    get x t = some (.number y) := by
  refine ⟨?_,stored wrote⟩
  simp [Expr.eval,read,computed,wrote]

theorem short {l : Expr} {s t a} (left : l.eval s = some (a,t)) (stop : a.truth = false)
    (r : Expr) : (Expr.both l r).eval s = some (a,t) := by
  rw [Expr.eval,left]
  change (if a.truth then r.eval t else some (a,t)) = _
  rw [stop]; rfl

end JsProof.Test262.Asi
