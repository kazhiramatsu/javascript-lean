import Test262FunctionAliasNest
import Test262ArraySyntax

/-!
An object identity passed by value remains shared between actuals and the caller. The own write is visible even when the function's ordinary completion is discarded. Two-place decimal tokens use exact rational rounding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionAlias
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open FunctionNew (ordinary base dataAt Form)
open Values (Text)
open FunctionReturn (World State Frame enter Env setup putAt readAt create initial)

namespace ObjectArgument

inductive Field
  | foo
  | circle
  | exponential
  deriving Lean.ToExpr

def Field.name : Field → String
  | .foo => "foo"
  | .circle => "PI"
  | .exponential => "E"

def Field.direct : Field → Bool
  | .foo => true
  | _ => false

def Field.names (field : Field) : List String := if field.direct then ["__arg"] else []

def heap (field : Field) : World :=
  ((setup "__func" field.names.length).allocate {prototype := some 0}).2

def same (strict : Bool) (field : Field) (i : ObjectId) : Option V :=
  let f := enter strict field.names [.object i]
  if field.direct then f.get "__arg" else some (f.argument 0)

theorem points_to (strict field i) : same strict field i = some (.object i) := by
  cases field <;> cases strict <;> rfl

def code (strict : Bool) (field : Field) (x : V) : TryFlow.Action World V := fun h => do
  let .object i ← same strict field 6 | none
  FunctionReturn.write i field.name x h

def written (field : Field) (x : V) := dataAt (heap field) 6 field.name x true

def run (strict : Bool) (field : Field) (x : V) : Option V := do
  let (.ok (.primitive .undef),t) ← ReturnFlow.invoke .undef (code strict field x) (heap field) | none
  readAt t 6 field.name

theorem reaches_caller (strict field x) :
    let h := heap field
    let t := written field x
    Set FunctionReturn.reject h 6 (key field.name) x (.object 6) 4 (.normal true,t) ∧
    ReturnFlow.Invocation .undef (code strict field x) h (.ok .undef) t ∧
    Get FunctionReturn.reject t 6 (key field.name) (.object 6) 4 (.normal x,t) ∧
    run strict field x = some x := by
  cases field <;> cases strict <;> exact ⟨Objects.set_iff.mpr rfl,ReturnFlow.invoke_iff.mp rfl,
    Objects.get_iff.mpr rfl,rfl⟩

def hundredths (n : Nat) : Values.Number :=
  .fromMagnitude false (Decimal.rank (n * Decimal.scale) 100)

theorem rounded (n : Nat) : Decimal.Rounded false n 100 (hundredths n) :=
  (Decimal.ofRatio_iff false n 100 _).mp rfl

inductive Scalar
  | num (v : Nat)
  | str (v : Text)
  | cents (n : Nat)
  deriving DecidableEq, Lean.ToExpr

def Scalar.value : Scalar → V
  | .num n => GeneratorMeta.num n
  | .str s => .primitive (.text s)
  | .cents n => .primitive (.number (hundredths n))

end ObjectArgument

end JsProof.Test262.FunctionAlias
