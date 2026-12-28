import Test262FunctionComputeClosure

/-!
Named function expressions see a private self reference. A call may read its formal, observe extra actual arguments and concatenate text. Conversion uses NumberText.render and demands the original canonical number on reparsing. The two record call forms share ordinary property lookup on the allocated data object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionCompute
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open Values (Number Text)
open FunctionReturn (Frame Env enter)
open FunctionResolution (string)
open Compound.ArithmeticNumber (sum product)

namespace Inline

inductive Shape
  | identity (x : Nat)
  | coerce (x : Nat) (s : Text)
  | join (a sep b : Text)
  deriving Lean.ToExpr

def Shape.params : Shape → List String
  | .identity .. | .coerce .. => ["arg"]
  | .join .. => []

def Shape.actual : Shape → List V
  | .identity x => [num x]
  | .coerce x s => [num x,string s]
  | .join a _ b => [string a,string b]

def activate (strict : Bool) (p : Shape) :=
  enter strict p.params p.actual [("__func",.object 5)]

def invoke (strict : Bool) (p : Shape) : Option V := do
  let f := activate strict p
  match p with
  | .identity _ => f.get "arg"
  | .coerce .. => ObjectBox.plus (← f.get "arg") (f.argument 1)
  | .join _ sep _ =>
    let u ← ObjectBox.plus (f.argument 0) (string sep)
    ObjectBox.plus u (f.argument 1)

def value : Shape → Option V
  | .identity n => some (num n)
  | .coerce n text => do pure (string ((← NumberText.render (.ofNat n)) ++ text))
  | .join a b c => some (string ((a ++ b) ++ c))

theorem argument (strict p) : invoke strict p = value p := by
  cases p with
  | identity n => rfl
  | coerce n s =>
    change ObjectBox.plus (num n) ((activate strict (.coerce n s)).argument 1) = _
    have actual : (activate strict (.coerce n s)).argument 1 = string s := by cases strict <;> rfl
    rw [actual]
    rfl
  | join a b c => cases strict <;> rfl

theorem numeral {strict n text v} (ok : invoke strict (.coerce n text) = some v) :
    ∃ ds, NumberText.render (.ofNat n) = some ds ∧ v = string (ds ++ text) ∧
      NumericText.toNumber ds = some (NumberText.canonical (.ofNat n)) := by
  rw [argument] at ok
  obtain ⟨ds,showing,e⟩ := unpack ok
  cases e
  exact ⟨ds,showing,rfl,NumberText.roundtrip showing⟩

def publish (result : V) : Option (List V) := do
  let g ← VariableGlobal.write (VariableGlobal.global "x") (.name "x") result
  guard ((VariableGlobal.value g (.name "__func")).isNone)
  pure [← VariableGlobal.value g (.name "x"),str "undefined"]

theorem local_name (strict p result) :
    (activate strict p).get "__func" = some (.object 5) ∧
    publish result = some [result,str "undefined"] := by
  cases p <;> exact ⟨rfl,rfl⟩

def run (strict : Bool) (p : Shape) : Option (List V) := do publish (← invoke strict p)

theorem reports (strict p) : run strict p = (value p).bind publish := by
  unfold run
  rw [argument]
  rfl

end Inline

namespace Fields

structure Input where
  a : Text
  sep : Text
  b : Text
  expected : Text
  kind : Text
  deriving Lean.ToExpr

def obj (p : Input) : Object :=
  {prototype := some 0,properties := [(key "name",.fresh (string p.a)),(key "surname",.fresh (string p.b))]}

def read (h : Heap Unit) (v : V) (name : String) : Option V := do
  let .object i := v | none
  let (.normal x,_) ← Objects.get FunctionNew.deny h i (key name) v 2 | none
  pure x

def run (strict useArg : Bool) (p : Input) : Option V := do
  let h : Heap Unit := ⟨[{},obj p],()⟩
  let frame := enter strict (if useArg then ["arg"] else []) [.object 1]
  let v ← if useArg then frame.get "arg" else some (frame.argument 0)
  let x ← read h v "name"
  let left ← ObjectBox.plus x (string p.sep)
  let y ← read h v "surname"
  ObjectBox.plus left y

def result (p : Input) := string ((p.a ++ p.sep) ++ p.b)

theorem own (p : Input) :
    (obj p).own (key "name") = some (.fresh (string p.a)) ∧
    (obj p).own (key "surname") = some (.fresh (string p.b)) := ⟨rfl,rfl⟩

theorem same (strict useArg p) : run strict useArg p = some (result p) := by
  cases useArg <;> cases strict <;> rfl

end Fields

end JsProof.Test262.FunctionCompute
