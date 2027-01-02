import FlowResizeCoercion
import FlowResizeStableArray
import FlowTypedRelativeAt
import Test262IteratorAt
import Test262TypedRABAt

/-! Capture length before ToIntegerOrInfinity. The subsequent indexed
Get chooses the backing block from the possibly updated heap. -/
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
open IteratorAt (Context plain Shrink)
open IteratorRegrow (Views)
open IteratorResizeCallback (cells normalize emitted)
open TypedArrayResize (format)
open Objects.TypedArrays.Relative (CheckedAt)
open Objects.ArrayRange (index)
variable {a : Context} {vs : Views} {c : Shrink} {result : Objects.Completion V}

def get (a : Context) (i : Nat) (k : Objects.Key) : Code Memory (Objects.Completion V) :=
  require (i = owner) <| .read fun h =>
    if k = lengthKey then .done (.normal (Objects.Iteration.ArrayFrom.index (a.size h)))
    else fetch k.arrayIndex fun j =>
      (isolate (a.block h) (ResizeStable.slot a.region a.kind a.little j)).bind fun cell =>
        .done (.normal (cell.1.getD .undef))

theorem get_eq (a : Context) (i : Nat) (k : Objects.Key) (h : Memory) :
    effect (get a i k) h = a.get h i k := by
  rw [get,Flow.Linear.require_eq,Context.get]
  apply Flow.Linear.continue_eq;intro
  rw [effect]
  by_cases len : k = lengthKey
  · rw [ite_eq_left len,ite_eq_left len];rfl
  · rw [ite_eq_right len,ite_eq_right len,Flow.Linear.lookup]
    apply Flow.Linear.continue_eq;intro j
    have slot := Flow.Linear.trace_iff.mp ((ResizeStable.slot_iff
      (r:=a.region) (e:=a.kind) (le:=a.little) (b:=a.block h) (i:=j)).mpr rfl)
    rw [Flow.Linear.sequence,Flow.Linear.isolate_eq,slot]
    rfl

def hooks (a : Context) : Flow.IndexSearch.Methods IteratorResizeCallback.State Empty Empty where
  box _ := .blocked "unexpected receiver"
  get := get a
  has _ _ := .blocked "at does not probe for holes"
  convert := convert a.edit

theorem supported (a : Context) : Flow.IndexSearch.Models machine (hooks a) a.ops := by
  constructor
  · exact fun _ => Implements.blocked _
  · intro i k h v t
    rw [Flow.Linear.runs_iff]
    change effect (get a i k) h = some (v,t) ↔ a.get h i k = some (v,t)
    rw [get_eq]
  · exact fun _ _ => Implements.blocked _
  · exact convert_iff a.edit

def borrowed (a : Context) (v : V) :=
  Flow.RelativeAt.ordinary (hooks a) (.object owner) v

theorem borrowed_iff {arg : V} :
    Trace (borrowed a arg) IteratorSearch.start (.normal v) t ↔ a.Executed arg t v :=
  Flow.RelativeAt.ordinary_trace (supported a)

def direct (a : Context) (size : Option Nat) (v : V) :=
  Flow.RelativeAt.typed (hooks a) size owner v

theorem direct_iff {size : Option Nat} :
    Trace (direct a size v) h result t ↔ CheckedAt a.ops size h owner v (result,t) :=
  Flow.VM.execution_iff.trans
    ((Flow.RelativeAt.typed_iff (m:=hooks a) (ops:=a.ops)
      (supported a).get (supported a).convert size owner v).trans Objects.TypedArrays.Relative.read_iff)

end JsProof.Test262.ResizeAt
