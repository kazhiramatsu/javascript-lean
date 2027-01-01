import FlowLinearSweep
import FlowTypedArrayFactoryBuild
import Test262BufferView

/-!
The first argument supplies the brand. A missing argument becomes
undefined. A backing buffer access uses the object's real receiver
before the separate isView test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferViewComposition
open Values Objects Objects.Buffers Objects.Buffers.Viewed Flow.Linear Flow.Linear.Sample
open BufferView LinearSweep
open TypedArrays
open TypedArrayFamily (Factory Visits visits_iff)
open TypedArrayStates (target bufferId)
variable {p : BufferView.Program} {strict alias answer : Bool} {arg : Argument} {n : Nat}
  {e : Element} {f : Factory} {b : Batch}


def probe (slots : Viewed.Slots) (_alias : Bool) (args : List Objects.Value) : Code Unit Bool :=
  let x := args.head?.getD .undef
  match TypedArrays.read slots.typed x with
  | some _ => .done true
  | none => .read fun _ => .done (DataViews.read slots.data x).isSome

theorem probe_eq (slots : Viewed.Slots) (al : Bool) (args : List Objects.Value) :
    effect (probe slots al args) () = some (isView slots (receiver al) args,()) := by
  unfold probe isView
  dsimp only
  cases TypedArrays.read slots.typed (args.head?.getD .undef) <;> rfl

theorem branded {slots : Viewed.Slots} {args : List Objects.Value} :
    Seen (probe slots alias args) true ↔ HasView slots (args.head?.getD .undef) := by
  rw [Seen,trace_iff,probe_eq,← isView_iff slots (receiver alias) args]
  cases isView slots (receiver alias) args <;> constructor <;> intro ok <;> cases ok <;> rfl

def dataArgument (d : BufferView.Data) : Code Unit Objects.Value :=
  Flow.Linear.require (d.offset + d.count ≤ d.length) <|
    if d.buffer then
      fetch (get (readBuffer d.slots) (realm d.derived) 6 (key "buffer") (.object 6) 3) fun
        | (.normal x,_) => .done x
        | _ => .blocked "buffer getter failed"
    else .done (.object 6)

theorem data_eq (d : BufferView.Data) :
    effect (dataArgument d) () = d.argument.map fun v => (v,()) := by
  rw [dataArgument,Flow.Linear.require,Data.argument]
  by_cases ok : d.offset + d.count ≤ d.length
  · rw [ite_eq_left ok,ite_eq_left ok]
    split
    · unfold Data.slots
      rw [get_iff.mp (data_access ..)]
      rfl
    · rfl
  · rw [ite_eq_right ok,ite_eq_right ok];rfl

theorem constructed {d : BufferView.Data} {v : Objects.Value}
    (ok : Seen (dataArgument d) v) : Inherits d.derived ∧
    d.slot.size 6 (.live d.length) = some d.count ∧ d.slots.data 6 = some d.slot ∧
    (d.buffer = true → Get (readBuffer d.slots) (realm d.derived) 6 (key "buffer")
      (.object 6) 3 (.normal v,realm d.derived)) := by
  apply d.created
  rw [Seen,trace_iff,data_eq] at ok
  cases h : d.argument with
  | none => rw [h] at ok;cases ok
  | some _ => rw [h] at ok;cases ok;rfl

def ask (al : Bool) : Argument → Code Unit Bool
  | .missing => probe {} al []
  | .primitive v => probe {} al [.primitive v]
  | .object | .array => probe {} al [.object 8]
  | .dataConstructor => probe {} al [.object 0]
  | .backing _ => probe {} al [.object 5]
  | .sample d => (dataArgument d).bind fun x => probe d.slots al [x]

theorem ask_eq (al : Bool) (arg : Argument) :
    effect (ask al arg) () = (evaluate al arg).map fun v => (v,()) := by
  cases arg with
  | sample d =>
    rw [ask,Flow.Linear.sequence,data_eq,evaluate]
    cases d.argument with
    | none => rfl
    | some v => exact probe_eq ..
  | _ => rw [ask,probe_eq];rfl

def attempt (al : Bool) (t : Probe) : Code Unit Nat :=
  (ask al t.argument).bind fun v => Flow.Linear.require (v = t.expected) (.done 1)

theorem attempt_iff {t : Probe} :
    Seen (attempt alias t) n ↔ evaluate alias t.argument = some t.expected ∧ n = 1 := by
  rw [attempt,composed]
  constructor
  · rintro ⟨v,one,last⟩
    obtain ⟨rfl,eq⟩ := required.mp last
    rw [Seen,trace_iff,ask_eq] at one
    cases h : evaluate alias t.argument with
    | none => rw [h] at one;cases one
    | some v => rw [h] at one;cases one;exact ⟨rfl,done.mp eq⟩
  · rintro ⟨eq,rfl⟩
    refine ⟨t.expected,?_,required.mpr ⟨rfl,done.mpr rfl⟩⟩
    rw [Seen,trace_iff,ask_eq,eq];rfl

end JsProof.Test262.BufferViewComposition
