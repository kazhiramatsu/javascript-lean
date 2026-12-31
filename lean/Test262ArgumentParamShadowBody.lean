import Test262ArgumentParamShadowProjection
import Test262PropertyHelper

/-! The variable declaration is hoisted and initialized from the parameter object. Its optional initializer and all later assignments affect only the inner binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentParamShadow
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open ParameterScope (Closure Region Chain parameters variables)

inductive Action where
  | assign (n : Nat)
  | check (x : Actual) (y : Operand)
  deriving Lean.ToExpr

structure Block where
  name : String
  initializer : Option Nat
  body : List Action
  deriving Lean.ToExpr

abbrev Program := List Block

def Block.commands (b : Block) :=
  match b.initializer with
  | none => b.body
  | some n => .assign n::b.body

def run (i : ObjectId) : List Action → V → Bool
  | [],_ => true
  | .assign n::xs,_ => run i xs (num n)
  | .check x y::xs,v => Test262.Properties.same (x.val i v) (y.val i v) && run i xs v

inductive Steps (i : ObjectId) : Activation → List Action → Prop where
  | stop : Steps i s []
  | assign (write : assign s (num n) = some t)
      (remains : invoke t = some (.object i)) (rest : Steps i t xs) :
      Steps i s (.assign n::xs)
  | checked (lhs : Obtained s x v) (rhs : Evaluates s y w)
      (same : v = w) (rest : Steps i s xs) : Steps i s (.check x y::xs)

theorem stepped {i xs v} (ok : run i xs v = true) : Steps i (scope i v) xs := by
  induction xs generalizing v with
  | nil => exact .stop
  | cons a xs ih =>
    cases a with
    | assign n => exact .assign (rebound i v (num n)) (returned i (num n)).2 (ih ok)
    | check x y =>
      obtain ⟨good,tail⟩ := Bool.and_eq_true_iff.mp ok
      exact .checked (obtained i v x) (evaluated i v y)
        ((Test262.Properties.same_iff _ _).mp good) (ih tail)

def Block.Pass (b : Block) :=
  Created ∧ ∃ s, createdVars argumentId = some s ∧
    load s = some (.object argumentId) ∧ invoke s = some (.object argumentId) ∧
    Steps argumentId s b.commands

theorem block_pass {b : Block} (ok : run argumentId b.commands (.object argumentId) = true) :
    b.Pass :=
  ⟨created,_,copied argumentId,rfl,rfl,stepped ok⟩

end JsProof.Test262.ArgumentParamShadow
