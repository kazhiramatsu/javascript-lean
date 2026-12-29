import Test262JSONStringify
import ObjectToPrimitiveLaws

/-! Closed conversion, toJSON and replacer bodies. An abrupt result
means a newly constructed Test262Error. The exposed observation only
uses its constructor identity. No host exception is treated as proof. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONMethodBody
open Values (Text)
open GeneratorMeta (V)
open JSONDirect (Literal)
open JSONStringValue (Term Tag)

inductive Basic where
  | raises
  | give (value : Literal)
  deriving Repr, Lean.ToExpr

structure Factory where
  tag : Tag
  seed : Literal
  toString : Basic
  valueOf : Basic
  deriving Repr, Lean.ToExpr

inductive Exit where
  | fail
  | value (expr : Term)
  | fresh (factory : Factory)
  deriving Repr, Lean.ToExpr

def Basic.exit : Basic → Exit
  | .raises => .fail
  | .give value => .value (.literal value)

inductive Code where
  | always (body : Exit)
  | whenValue (test : Literal) (body : Exit)
  | whenBigInt (body : Exit)
  deriving Repr, Lean.ToExpr

inductive CallableExpr where
  | term (tree : Term)
  | fn (code : Code)
  | object (name : Text) (value : CallableExpr)
  | getter (name : Text)
  deriving Repr, Lean.ToExpr

def safe : Nat → Term → Bool
  | 0,_ => false
  | _+1,.emptyFunction => false
  | n+1,.array terms => terms.all fun x => x.all (safe n)
  | n+1,.record fields => fields.all (fun kv => safe n kv.2)
  | _+1,_ => true

def equal (left : V) (right : Values.Datum) : Bool :=
  match left,right with
  | .primitive (.number x),.number y => x.strictEqual y
  | .primitive x,y => decide (x = y)
  | _,_ => false

def select (code : Code) (args : List V) : Option (Sum V Exit) := do
  match code with
  | .always body => return .inr body
  | .whenValue test body =>
    let [_,v] := args | none
    let datum ← test.eval
    return if equal v datum then .inr body else .inl v
  | .whenBigInt body =>
    let [_,v] := args | none
    if let .primitive (.big _) := v then return .inr body
    return .inl v

theorem preserved {v body k d} {test : Literal} (value : test.eval = some d) (different : equal v d = false) :
    select (.whenValue test body) [k,v] = some (.inl v) := by
  rw [select,value]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [different]
  rfl

theorem bigint (x : Int) (body : Exit) (k : V) :
    select (.whenBigInt body) [k,.primitive (.big x)] = some (.inr body) := rfl

end JsProof.Test262.JSONMethodBody
