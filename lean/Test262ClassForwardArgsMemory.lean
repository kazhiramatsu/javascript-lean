import Test262ClassCaptureArgsObject
import ObjectCountedLoop

/-!
Distinct formal arity and actual arguments. Each class constructor has its own strict arguments object. The projected counter heap is updated by ordinary [[Set]].
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassForwardArgs
open JsProof.Objects
open JsProof.Values (Text)
open GeneratorMeta (V key num flag ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken)

open TargetSuper (fresh origin extendsFrom heritage build args Ran explicit explicit_done)
open FunctionNew (deny)
open CallTarget (Store)
open ClassCaptureArgs (OwnRead actual_length actual_index)

structure Pair where
  left : Nat
  right : Nat
  deriving Repr, Lean.ToExpr

def Pair.values (x : Pair) : List V := [num x.left,num x.right]

structure Observed where
  size : Nat
  first : Nat
  second : Nat
  deriving Repr, Lean.ToExpr

def Matches (x : Pair) (p : Observed) : Prop :=
  2 = p.size ∧ x.left = p.first ∧ x.right = p.second

def matchesArgs (x : Pair) (p : Observed) :=
  decide (2 = p.size) && decide (x.left = p.first) && decide (x.right = p.second)

structure Inspected (x : Pair) (p : Observed) : Prop where
  values : Matches x p
  size : OwnRead x.values Assign.lengthKey (num p.size)
  first : OwnRead x.values (Assign.indexKey 0) (num p.first)
  second : OwnRead x.values (Assign.indexKey 1) (num p.second)

theorem inspected_iff {x p} : matchesArgs x p = true ↔ Inspected x p := by
  rw [matchesArgs,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨length,a⟩,b⟩
    refine ⟨⟨length,a,b⟩,?_,?_,?_⟩
    · rw [← length]
      exact actual_length x.values
    · rw [← a]
      exact actual_index (by decide : 2 ≤ Arrays.maxLength) (by decide) rfl
    · rw [← b]
      exact actual_index (by decide : 2 ≤ Arrays.maxLength) (by decide) rfl
  · exact fun h => ⟨⟨h.values.1,h.values.2.1⟩,h.values.2.2⟩

def zero (k : String) : Key × Descriptor := (key k,.fresh (num 0))
def counts : Object :=
  {prototype := some 0,properties := [zero "base",zero "subclass",zero "subclass2"]}
def start : Store := ⟨[{}, {prototype := some 0},counts],()⟩
def born (proto : ObjectId) (h : Store) := (h.allocate (FunctionNew.Base.fresh 0 (.object proto))).2
def raised (k : String) (n : Nat) (h : Store) :=
  let o := (h.node 2).getD {}
  h.setNode 2 (o.put (key k) (.fresh (num (n+1))))

def Read (h : Store) (id : ObjectId) (k : String) (n : Nat) :=
  Get deny h id (key k) (.object id) 1 (.normal (num n),h)

def Incremented (h : Store) (k : String) (n : Nat) (t : Store) :=
  Read h 2 k n ∧ CountedLoop.Increment n ∧
    Set deny h 2 (key k) (num (n+1)) (.object 2) 1 (.normal true,t)

def bump (k : String) (n : Nat) (h : Store) : Option Store := do
  let (.normal true,t) ← Objects.set deny h 2 (key k) (num (n+1)) (.object 2) 1 | none
  pure t

theorem writes {h k n t} (step : Incremented h k n t) : bump k n h = some t := by
  rw [bump,set_iff.mp step.2.2]
  rfl

def frame (p : Observed) (n : Nat) (_ _ : ObjectId) (xs : List V) :
    FunctionNew.Base.Body Unit := fun _ h => do
  let t ← bump "base" n h
  let vs := [num p.first,num p.second]
  guard (xs = vs)
  guard (xs.length = p.size)
  pure (.normal .undef,t)

theorem accepted {p x} (good : Inspected x p) (n i j id h t)
    (step : Incremented h "base" n t) :
    frame p n i j x.values id h = some (.normal .undef,t) := by
  have l := good.values.1
  have a := good.values.2.1
  have b := good.values.2.2
  rw [frame,writes step,Pair.values,← a,← b,← l]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  unfold guard
  rw [ite_eq_left rfl]
  rfl

end JsProof.Test262.ClassForwardArgs
