import Test262DataViewPrimitiveRead

/-! Execute the setup with the existing byte machine. Each observation
checks the view brand before running the closed coercion object. The
primitive returned by that object determines ToIndex. The target
DataView is only read during these assertions. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewPrimitive
open Objects DataViews
open DataViewBytes (World Event)

def number (n : Nat) : DataViewRange.Arg := .literal (.constant (.whole false n))

def store (view : String) (entry : Nat × Nat) : DataViewBytes.Action :=
  .invoke ⟨view,⟨true,.uint8⟩,.atom (.arg (number entry.1)),some (number entry.2),
    .atom (.arg (.literal (.constant .undef)))⟩ none

def setup (p : Program) : DataViewBytes.Program :=
  .bind p.scope.buffer (.buffer p.size) true ::
  .bind p.scope.view (.view (.named p.scope.buffer) p.start p.length) true ::
  p.stores.map (store p.scope.view)

abbrev Offset := Except DataViews.Error Nat

def toOffset : Objects.Completion Objects.Value → Option Offset
  | .typeError => some (.error .typeError)
  | .throwValue e => some (.error (.thrown e))
  | .normal (.primitive (.big _)) | .normal (.symbol _) => some (.error .typeError)
  | .normal (.primitive d) => do return toIndex (← ArrayScripts.primitiveNumber d)
  | .normal (.object _) => none

def actualCtor (h : ResultHeap) (id : ObjectId) : Option ObjectId := do
  let (.normal (.object ctor),_) ← Objects.get noGetter h id constructorKey (.object id) 2 | none
  return ctor

theorem ctor_iff {id : ObjectId} :
    actualCtor h id = some ctor ↔
      ∃ t, Get noGetter h id constructorKey (.object id) 2 (.normal (.object ctor),t) := by
  constructor
  · intro ok
    obtain ⟨⟨result,t⟩,found,rest⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal v =>
      cases v with
      | object => cases rest;exact ⟨_,get_iff.mpr found⟩
      | _ => cases rest
    | _ => cases rest
  · rintro ⟨_,hit⟩
    rw [actualCtor,get_iff.mp hit];rfl

def accepts (h : ResultHeap) :
    Expected → Except DataViews.Error Objects.Value → Bool
  | .value n,.ok v => Properties.same v (.primitive (.big n))
  | .range,.error .rangeError | .typeError,.error .typeError => true
  | .raised e,.error (.thrown (.object id)) => decide (actualCtor h id = some e.ctor)
  | _,_ => false

def Matches (h : ResultHeap) :
    Expected → Except DataViews.Error Objects.Value → Prop
  | .value n,.ok v => v = .primitive (.big n)
  | .range,.error .rangeError | .typeError,.error .typeError => True
  | .raised e,.error (.thrown (.object id)) =>
    ∃ t, Get noGetter h id constructorKey (.object id) 2 (.normal (.object e.ctor),t)
  | _,_ => False

theorem accepts_iff : accepts h expected actual = true ↔ Matches h expected actual := by
  cases actual with
  | ok v =>
    cases expected with
    | value => exact Properties.same_iff _ _
    | _ => exact ⟨(fun h => by cases h),False.elim⟩
  | error why =>
    cases why with
    | thrown e =>
      cases e <;> cases expected <;> first
        | exact ⟨(fun h => by cases h),False.elim⟩
        | exact decide_eq_true_iff.trans ctor_iff
    | _ =>
      cases expected <;> first
        | exact ⟨fun _ => True.intro,fun _ => rfl⟩
        | exact ⟨(fun h => by cases h),False.elim⟩

def input (w : World) (offset : Offset) (next : ResultHeap) : Conversions ResultHeap :=
  {index := fun _ => (offset,next)
   value := fun _ h => (.error .typeError,h)
   little := false
   observe := fun _ => w.scope.observe}

def request (w : World) (id : ObjectId) (t : Test) (offset : Offset) (next : ResultHeap) :=
  prepare (DataViewTable.slots w.scope.heap) (.object id) ⟨false,t.format⟩
    (input w offset next) (initial t.hooks)

def observe (w : World) : Except Failure Access → Option Event
  | .error why => some (.failed why)
  | .ok a => do
    guard (!a.op.write)
    return .read a (← inspect a.span a.op.format w.writes)

inductive Observed (w : World) : Except Failure Access → Event → Prop where
  | failed : Observed w (.error why) (.failed why)
  | read : a.op.write = false → inspect a.span a.op.format w.writes = some v →
      Observed w (.ok a) (.read a v)

theorem observe_iff : observe w result = some e ↔ Observed w result e := by
  constructor
  · intro ok
    cases result with
    | error => cases ok;exact .failed
    | ok a =>
      rw [observe] at ok
      cases writing : a.op.write with
      | true => rw [writing] at ok;cases ok
      | false =>
        rw [writing] at ok
        dsimp only [guard,Bind.bind,Option.bind] at ok
        cases seen : inspect a.span a.op.format w.writes with
        | none => rw [seen] at ok;cases ok
        | some v => rw [seen] at ok;cases ok;exact .read writing seen
  · intro ok
    cases ok with
    | failed => rfl
    | read nope seen => rw [observe,nope,seen];rfl

def perform (w : World) (id : ObjectId) (t : Test) : Option (Reply × Event) := do
  let r ← convert t.hooks
  let index ← toOffset r.1
  let (result,next) := request w id t index r.2
  let event ← observe w result
  guard (accepts next t.expected event.reply)
  return (r,event)

inductive Performed (w : World) (id : ObjectId) (t : Test) : Reply → Event → Prop where
  | checked : Converted t.hooks r → toOffset r.1 = some index →
      Prepares (DataViewTable.slots w.scope.heap) (.object id) ⟨false,t.format⟩
        (input w index r.2) (initial t.hooks) (result,next) →
      Observed w result event → Matches next t.expected event.reply →
      Performed w id t r event

theorem perform_iff {id : ObjectId} : perform w id t = some (r,event) ↔ Performed w id t r event := by
  constructor
  · intro ok
    obtain ⟨reply,converted,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨offset,found,rest⟩ := Assign.bind_some_iff.mp more
    cases ev : request w id t offset reply.2 with
    | mk result next =>
      rw [ev] at rest
      obtain ⟨e,seen,done⟩ := Assign.bind_some_iff.mp rest
      dsimp only [guard] at done
      cases yes : accepts next t.expected e.reply with
      | true =>
        rw [yes] at done
        cases done
        exact .checked (converted_iff.mp converted) found (prepares_iff.mp ev)
          (observe_iff.mp seen) (accepts_iff.mp yes)
      | false => rw [yes] at done;cases done
  · intro ok
    cases ok with
    | checked converted found prepared seen yes =>
      rw [perform,converted_iff.mpr converted]
      dsimp only [Bind.bind,Option.bind]
      rw [found]
      dsimp only
      have computed : request w id t _ r.2 = (_,_) := prepares_iff.mpr prepared
      rw [computed]
      dsimp only
      rw [observe_iff.mpr seen]
      dsimp only
      rw [accepts_iff.mpr yes]
      rfl

end JsProof.Test262.DataViewPrimitive
