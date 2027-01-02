import FlowClassSearchRun
import FlowLinearOptional
import FlowLinearGuard
import FlowLinearIsolate
import FlowDataViewEvents
import Test262IteratorLocateStage

/-! The callback-backed buffer exposes length and indexed reads on
its receiver. Test the index type before accessing a cell, preserving
the distinction between a missing property and undefined. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeLocate
open IteratorResizeCallback (Memory initial concrete emitted cells)
open IteratorResize (Buffer Region Image owner)
open IteratorRegrow (Views)
open IteratorLocate (plan ops Call)
open Flow.Linear (Code machine effect require fetch isolate)
open Flow (Runs)
open Flow.Effect (Implements)
open Objects.Assign (lengthKey indexKey)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.ArraySearch (Offset truncate Method)
open Values (Number Datum Text)
open GeneratorMeta (V)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {e : Element} {le big raises : Bool} {r : Region} {b : Block} {s : Buffer}
  {vs : Views} {h t : Memory} {v : V} {val : Datum} {m : Method}
  {needle : Option Nat} {off : Option Number} {expected : Text}
open IteratorResizeCallback (getSlot hasSlot)
variable {p : IteratorResizeCallback.Plan}

def get (p : IteratorResizeCallback.Plan) (big : Bool) (i : Nat) (k : Objects.Key) :
    Code Memory (Objects.Completion V) :=
  require (i = owner) <| .read fun h =>
    if k = lengthKey then .done (.normal (Objects.Iteration.ArrayFrom.index (p.count h)))
    else fetch k.arrayIndex fun j => .done (.normal ((p.read big h j).getD .undef))

def has (p : IteratorResizeCallback.Plan) (big : Bool) (i : Nat) (k : Objects.Key) :
    Code Memory (Objects.Completion Bool) :=
  require (i = owner) <| fetch k.arrayIndex fun j => .read fun h =>
    .done (.normal (p.read big h j).isSome)

def convert : V → Code Memory (Objects.Completion Offset)
  | .primitive (.number x) => .done (.normal (truncate x))
  | _ => .blocked "numeric fromIndex required"

theorem get_eq (p : IteratorResizeCallback.Plan) (big : Bool) (i : Nat) (k : Objects.Key)
    (h : Memory) : effect (get p big i k) h = getSlot p big h i k := by
  rw [get,Flow.Linear.require_eq,getSlot]
  apply Flow.Linear.continue_eq;intro
  rw [effect]
  by_cases len : k = lengthKey
  · rw [ite_eq_left len,ite_eq_left len];rfl
  · rw [ite_eq_right len,ite_eq_right len,Flow.Linear.lookup];rfl

theorem has_eq (p : IteratorResizeCallback.Plan) (big : Bool) (i : Nat) (k : Objects.Key)
    (h : Memory) : effect (has p big i k) h = hasSlot p big h i k := by
  rw [has,Flow.Linear.require_eq,hasSlot]
  apply Flow.Linear.continue_eq;intro
  rw [Flow.Linear.lookup];rfl

def hooks (p : IteratorResizeCallback.Plan) (big : Bool) :
    Flow.IndexSearch.Methods IteratorResizeCallback.State Empty Empty :=
  ⟨fun _ => .blocked "unexpected receiver",get p big,has p big,convert⟩

theorem models (p : IteratorResizeCallback.Plan) (big : Bool) :
    Flow.IndexSearch.Models machine (hooks p big) (IteratorResizeCallback.base p big) := by
  constructor
  · exact fun _ => Implements.blocked _
  · intro i k h answer t
    rw [Flow.Linear.runs_iff]
    change effect (get p big i k) h = _ ↔ getSlot p big h i k = _
    rw [get_eq]
  · intro i k h answer t
    rw [Flow.Linear.runs_iff]
    change effect (has p big i k) h = _ ↔ hasSlot p big h i k = _
    rw [has_eq]
  · intro v h answer t
    rw [Flow.Linear.runs_iff]
    cases v with
    | object | symbol => exact Iff.rfl
    | primitive d => cases d <;> exact Iff.rfl

end JsProof.Test262.ResizeLocate
