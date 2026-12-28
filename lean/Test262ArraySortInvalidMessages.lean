import Test262ArraySortInvalidRealm
import Test262BigIntWidthInputs
import ObjectStringCreation

/-!
String(argument) is evaluated before entering assert.throws. Use a
symbolic source spelling for EscapeRegExpPattern (§22.2.6.13.1). It
only enters a diagnostic message. All accepted renderings give the
same comparator dispatch, with no assumption that source is "a".
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortInvalid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open ArrayEdge.Read (throwing)
open ArraySort (Method Executes)

inductive Fragment where
  | literal (s : Text)
  | regexp
  deriving Repr, Lean.ToExpr, DecidableEq

def Fragment.instantiate (source : Text) : Fragment → Text
  | .literal s => s
  | .regexp => [47] ++ source ++ [47,103]

def Arg.fragment : Arg → Option Fragment
  | .primitive (.big n) => (BigIntWidth.decimal n).map Fragment.literal
  | .primitive d => (ObjectBox.text (.primitive d)).map Fragment.literal
  | .symbol => some (.literal (Objects.Strings.Creation.descriptive none))
  | .emptyObject => some (.literal (Assignments.ascii "[object Object]"))
  | .emptyArray => some (.literal [])
  | .regexp => some .regexp

inductive Described (render : Text) : Arg → Text → Prop
  | primitive (d : Datum) : ObjectBox.text (.primitive d) = some s →
      Described render (.primitive d) s
  | integer : BigIntText.Literal s z → Described render (.primitive (.big z)) s
  | symbol : Described render .symbol (Objects.Strings.Creation.descriptive none)
  | blank : Described render .emptyObject (Assignments.ascii "[object Object]")
  | empty : Described render .emptyArray []
  | regexp : Described render .regexp ([47] ++ render ++ [47,103])

theorem scalar {d : Datum} {f : Fragment}
    (ok : (ObjectBox.text (.primitive d)).map Fragment.literal = some f)
    (render : Text) : Described render (.primitive d) (f.instantiate render) := by
  obtain ⟨s,read,rfl⟩ := Assign.map_some ok
  exact .primitive _ read

theorem described {a : Arg} {f : Fragment} (ok : a.fragment = some f) (render : Text) :
    Described render a (f.instantiate render) := by
  cases a with
  | primitive d =>
    cases d with
    | big z =>
      obtain ⟨s,dec,rfl⟩ := Assign.map_some ok
      exact .integer (BigIntWidth.decimal_read dec)
    | _ => apply scalar;exact ok
  | symbol => cases ok; exact .symbol
  | emptyObject => cases ok; exact .blank
  | emptyArray => cases ok; exact .empty
  | regexp => cases ok; exact .regexp

theorem symbol_without_new (h : Memory) (id : SymbolId) (ops : Objects.Strings.Ops State) :
    Objects.Strings.Creation.convert ops h false (.supplied (.symbol id) none) =
      some (.normal (Objects.Strings.Creation.descriptive none),h) := rfl

theorem number_roundtrip {n f} (ok : (Arg.primitive (.number n)).fragment = some f)
    (render : Text) : NumericText.toNumber (f.instantiate render) =
      some (NumberText.canonical n) := by
  obtain ⟨_,spell,rfl⟩ := Assign.map_some ok
  exact NumberText.roundtrip spell
end JsProof.Test262.ArraySortInvalid
