import Test262GlobalConstructorProbe
import Test262ConstructorValues
import Test262Globals
import Test262DynamicFunctionSyntax
import ObjectRegExpCompile
import ObjectDataViewIndex
import ObjectIteratorIndexedDrain

/-! The table is independent of the asserted result. The nine functions of
§19.2 have no [[Construct]]. The constructors have distinct entry points.
Only closed argument lists supported by the body projection are accepted. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalConstructor
open Objects
open Values (Number)
open Constructors (Argument Actual evaluate)

inductive Kind where
  | functionOnly
  | object | number | boolean | date | regexp | function | aggregate
  | buffer (shared : Bool)
  deriving Repr, Lean.ToExpr

def Kind.constructible : Kind → Bool
  | .functionOnly => false
  | _ => true

def Kind.strings : Kind → Bool
  | .function => true
  | _ => false

def resolve : String → Option Kind
  | "eval" | "parseInt" | "parseFloat" | "isNaN" | "isFinite"
  | "decodeURI" | "decodeURIComponent" | "encodeURI" | "encodeURIComponent" =>
    some .functionOnly
  | "Object" => some .object
  | "Number" => some .number
  | "Boolean" => some .boolean
  | "Date" => some .date
  | "RegExp" => some .regexp
  | "Function" => some .function
  | "AggregateError" => some .aggregate
  | "ArrayBuffer" => some (.buffer false)
  | "SharedArrayBuffer" => some (.buffer true)
  | _ => none

def lookup (name : String) : Option Kind := do
  guard (Properties.intrinsicArity name).isSome
  resolve name

theorem lookup_exact {name : String} {k : Kind} (ok : lookup name = some k) :
    (Properties.intrinsicArity name).isSome = true ∧ resolve name = some k :=
  DescriptorScripts.guard_then.mp ok

inductive Input where
  | none | decimal (n : Nat) | text | array
  deriving Repr, Lean.ToExpr

def Input.expressions : Input → List Argument
  | .none => []
  | .decimal n => [.literal (.number false n)]
  | .text => [.literal (.text [])]
  | .array => [.array]

def Input.values (args : Input) (start : Nat) := (evaluate start args.expressions).1

def Input.next (args : Input) (start : Nat) := (evaluate start args.expressions).2

theorem values (args : Input) (n : Nat) :
    Constructors.Arguments n args.expressions (args.values n) (args.next n) :=
  Constructors.evaluate_steps n _

open Objects.Iteration

def arrayWorld : Indexed.World Unit :=
  Indexed.start ⟨[{}, {prototype := some 0},Arrays.build (some 1) 0 []],()⟩ 2 .value

def iterate := Indexed.plain (S := Unit) ⟨0,1⟩

theorem no_errors :
    ∃ t, Indexed.Collected iterate arrayWorld [] t := by
  let t := ((Indexed.collect iterate 1 arrayWorld).getD ([],arrayWorld)).2
  exact ⟨t,((Indexed.collect_iff (fuel := 1)).mp rfl).1⟩

theorem empty_body :
    Test262.DynamicFunction.compile (Objects.DynamicFunction.separate []) =
      some (.function ⟨[],.implicit⟩) := rfl

theorem empty_pattern :
    RegExpCore.compile false .empty = RegExpCore.epsilon := rfl

end JsProof.Test262.GlobalConstructor
