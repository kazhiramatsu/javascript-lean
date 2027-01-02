import Test262IteratorSearchConversion
import FlowClassToPrimitiveExotic
import FlowTypedArrayMember
import FlowDataViewEvents
import FlowClassLinearFallback

/-! Resize through an argument's valueOf: first perform the ordinary
prototype lookups, then change the caller's heap when the matching
closure and receiver are invoked with an empty argument list. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAt
open IteratorResizeCallback (Memory concrete)
open IteratorResize (Buffer Region Image owner)
open IteratorSearch (Edit argument start closure update inert)
open Flow.Linear (Code machine effect require require_iff fetch isolate)
open Flow (Runs)
open Flow.Effect (Implements)
open GeneratorMeta (V)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.ArraySearch (Offset truncate)
open Objects.Assign (lengthKey indexKey)
open Values (Datum Number)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {s : Buffer} {r : Region} {b : Block}
  {h t : Memory} {i n : Nat} {v : V} {x : Number}

def methods (a : Edit) : Flow.Coercion.Methods IteratorResizeCallback.State Empty Empty where
  get i k := .read fun h => TypedIntrinsic.read inert i k h.nodes.length
  callable _ v := decide (v = .object closure)
  call f self args :=
    require (f = .object closure ∧ self = .object argument ∧ args = []) <|
      .read fun h => .write (update h) (.done (.normal (.primitive (.number a.value))))

theorem models (a : Edit) : Flow.Coercion.Models machine (methods a) a.methods := by
  constructor
  · intro i k h answer t
    rw [methods,Runs.read_iff,TypedIntrinsic.read_iff,Objects.get_iff]
    exact Iff.rfl
  · exact fun _ _ => rfl
  · intro f self args h answer t
    rw [methods,require_iff,Runs.read_iff,Runs.write_iff,Runs.done_iff,Edit.methods]
    dsimp only
    by_cases ready : f = .object closure ∧ self = .object argument ∧ args = []
    · rw [ite_eq_left ready,Option.some.injEq,Prod.mk.injEq]
      exact and_iff_right ready
    · rw [ite_eq_right ready]
      exact ⟨fun h => False.elim (ready h.1),fun bad => nomatch bad⟩

def primitive (a : Edit) (v : V) :=
  Flow.Coercion.run (methods a) Symbols.Constant.toPrimitive.id (some .number) v

theorem primitive_iff {a : Edit} {status : Objects.Completion V} :
    Trace (primitive a v) h status t ↔ Objects.Conversion.Exotic.Converts a.methods
      Symbols.Constant.toPrimitive.id h (some .number) v (status,t) :=
  Flow.VM.execution_iff.trans (Flow.Coercion.converts (models a))

def convert (a : Edit) (v : V) : Code Memory (Objects.Completion Offset) :=
  (primitive a v).bind fun
    | .normal (.primitive (.number y)) => .done (.normal (truncate y))
    | _ => .blocked "non-numeric offset"

theorem convert_eq (a : Edit) (v : V) (h : Memory) :
    effect (convert a v) h = a.convert h v := by
  rw [convert,Flow.Linear.sequence,primitive,
    Flow.Linear.effect_of_implements (Flow.Coercion.run_iff (models a) _ _ _),Edit.convert]
  cases Objects.Conversion.Exotic.run a.methods Symbols.Constant.toPrimitive.id h
      (some .number) v with
  | none => rfl
  | some pair =>
    obtain ⟨status,t⟩ := pair
    cases status with
    | typeError | throwValue => rfl
    | normal got =>
      cases got with
      | object | symbol => rfl
      | primitive d => cases d <;> rfl

theorem convert_iff (a : Edit) (v : V) :
    Implements machine (convert a v) (fun h => a.convert h v) := by
  intro h answer t
  rw [Flow.Linear.runs_iff,convert_eq]

end JsProof.Test262.ResizeAt
