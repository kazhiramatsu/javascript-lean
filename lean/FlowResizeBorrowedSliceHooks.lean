import FlowClassEditRun
import FlowResizeLocateHooks
import FlowResizeCoercion
import FlowArrayFromArray
import Test262IteratorResizeSliceCall

/-! Borrowed slice uses the typed view's length and indexed reads,
but always creates an ordinary result array. Coercing either boundary
can resize the underlying buffer before any index is probed. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.BorrowedSlice
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open IteratorResizeCallback (Memory)
open IteratorResize (Buffer Region Image owner extent span)
open GeneratorMeta (V num)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.Assign (lengthKey indexKey)
open TypedArrayResize (format)
open Flow.Linear (effect fetch require isolate)
open Values (Datum)
abbrev Slice := IteratorResizeSlice.Input
variable {a : Slice} {big le : Bool} {e : Element} {s : Buffer} {h t : Memory}
  {b after : Block} {i j k n : Nat} {args : List V}
open Objects.Iteration
open IteratorResizeSlice (finish)
open Flow.Effect (Implements)

def convert (a : Slice) : V → Code Memory (Objects.Completion Objects.ArraySearch.Offset)
  | .primitive .undef => .done (.normal (.natural 0))
  | .primitive (.number n) => .done (.normal (Objects.ArraySearch.truncate n))
  | .object id =>
    match a.edit with
    | none => .blocked "unexpected object argument"
    | some edit => ResizeAt.convert edit (.object id)
  | _ => .blocked "unsupported argument"

theorem convert_eq (a : Slice) (v : V) (h : Memory) :
    effect (convert a v) h = a.convert h v := by
  cases v with
  | primitive d => cases d <;> rfl
  | symbol => rfl
  | object id =>
    rw [convert,IteratorResizeSlice.Input.convert]
    cases a.edit with
    | none => rfl
    | some edit => exact ResizeAt.convert_eq edit (.object id) h

def hooks (a : Slice) (big : Bool) : Flow.IndexSearch.Methods IteratorResizeCallback.State Empty Empty :=
  {ResizeLocate.hooks a.plan big with convert:=convert a}

theorem lookup (a : Slice) (big : Bool) :
    Flow.IndexSearch.Models machine (hooks a big) (a.ops big).base := by
  have base := ResizeLocate.models a.plan big
  refine ⟨base.box,base.get,base.has,?_⟩
  intro v h answer t
  rw [Flow.Linear.runs_iff, hooks]
  dsimp only
  rw [convert_eq]
  exact Iff.rfl

def allocate (id n : Nat) : Code Memory (Objects.Completion Nat) :=
  if id = owner then Flow.FromPlan.arrayTarget IteratorIndexed.arrayProto (some n)
  else .blocked "unexpected receiver"

theorem allocate_eq (a : Slice) (big : Bool) (id n : Nat) (h : Memory) :
    effect (allocate id n) h = (a.ops big).allocate h id n := by
  by_cases valid : id = owner
  · subst id
    rw [allocate,ite_eq_left rfl,Flow.FromPlan.array_target,IteratorResizeSlice.allocated]
  · change _ = Objects.ArraySpecies.create IteratorResizeCallback.species h id n
    rw [allocate,ite_eq_right valid,Objects.ArraySpecies.create]
    dsimp only [IteratorResizeCallback.species]
    rw [ite_eq_right valid]
    rfl

def resize (id : Nat) (k : Objects.Key) (v : V) : Code Memory (Objects.Completion Unit) :=
  require (decide (k = lengthKey) = true) <|
    match v with
    | .primitive (.number n) => fetch (Objects.Arrays.asLength n) (Flow.FromPlan.arrayLength id)
    | _ => .blocked "non-number length"

theorem resize_eq (id : Nat) (k : Objects.Key) (v : V) (h : Memory) :
    effect (resize id k v) h = finish h id k v := by
  unfold resize finish
  rw [Flow.Linear.require_eq]
  apply Flow.Linear.continue_eq
  intro _
  cases v with
  | primitive d =>
    cases d with
    | number n =>
      dsimp only
      rw [Flow.Linear.lookup]
      cases Objects.Arrays.asLength n with
      | none => rfl
      | some len => exact Flow.FromPlan.array_length id len h
    | _ => rfl
  | _ => rfl

def methods (a : Slice) (big : Bool) : Flow.EditSchedule.Methods IteratorResizeCallback.State Empty Empty where
  base := hooks a big
  allocate := allocate
  create := Flow.FromPlan.arrayDefine
  put := resize
  erase _ _ := .blocked "slice never deletes"

theorem models (a : Slice) (big : Bool) :
    Flow.EditSchedule.Models machine (methods a big) (a.ops big) := by
  refine ⟨lookup a big,?_,?_,?_,fun _ _ => Implements.blocked _⟩
  · intro id n h answer t
    rw [Flow.Linear.runs_iff,methods]
    dsimp only
    rw [allocate_eq a big]
  · intro id j v h answer t
    rw [Flow.Linear.runs_iff,methods]
    dsimp only
    rw [Flow.FromPlan.array_define]
    exact Iff.rfl
  · intro id k v h answer t
    rw [Flow.Linear.runs_iff,methods]
    dsimp only
    rw [resize_eq]
    exact Iff.rfl

end JsProof.Test262.BorrowedSlice
