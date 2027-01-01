import FlowClassValueCell
import FlowClassSuperStore

/-! A lexical body reads its captured self. A private read uses the
    actual caller and the captured owner. A super store starts at the
    captured home but writes through the original lexical receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassFieldValue.ValueFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Values (Datum Text)
open ObjectBox (World)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (noCalls no_calls)
open Flow.Linear (Cell isolate isolate_eq)
open Flow.Linear.Commands (receipt)

def store (c : Capture) (name : String) (d : Datum) : Code (Objects.Completion V) :=
  heap.embed <| Flow.OrdinarySuper.assignment plain noCalls true c.home
    (.done (.normal (.object c.self))) (.done (.normal (str name))) (.done (.normal (.primitive d)))

theorem store_effect (c name d s) :
    effect (store c name d) s =
      (Assignment.run (actions c name d) s.heap).map fun pair =>
        (pair.1,{s with heap := pair.2}) := by
  rw [store,Cell.embedded,effect_of_implements (Flow.OrdinarySuper.assignment_iff
    (receiver := constant (.object c.self)) (index := constant (str name))
    (rhs := constant (.primitive d)) no_calls (Flow.Effect.Implements.done _)
    (Flow.Effect.Implements.done _) (Flow.Effect.Implements.done _) true c.home)]
  rfl

def invoke (c : Capture) (caller : ObjectId) : Code V :=
  match c.fn.body with
  | .result d => .done (.primitive d)
  | .lexical => .done (.object c.self)
  | .readPrivate => .read fun s => fetch (s.slot ⟨caller,c.owner,"field"⟩) .done
  | .assign name d =>
    (store c name d).bind fun
      | .normal _ => .done .undef
      | _ => .blocked "abrupt super assignment"

theorem invoke_effect (c caller s) :
    effect (invoke c caller) s = ClassFieldValue.invoke c s caller := by
  rw [invoke,ClassFieldValue.invoke]
  cases c.fn.body with
  | readPrivate =>
    dsimp only [effect]
    cases s.slot ⟨caller,c.owner,"field"⟩ <;> rfl
  | assign name d =>
    dsimp only
    rw [sequence,store_effect]
    cases Assignment.run (actions c name d) s.heap with
    | none => rfl
    | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl
  | _ => rfl

def call (id : ObjectId) (name : String) : Code V :=
  (read id name).bind fun
    | .object fn => .read fun s => fetch (s.closure fn) fun c => invoke c id
    | _ => .blocked "missing closure"

theorem call_effect (id name s) :
    effect (call id name) s = ClassFieldValue.call s id name := by
  rw [call,sequence,read_effect,ClassFieldValue.call]
  cases ObjectBox.read s.heap id (key name) with
  | none => rfl
  | some v =>
    cases v with
    | object fn =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,effect]
      cases s.closure fn with
      | none => rfl
      | some c => exact invoke_effect c id s
    | _ => rfl

theorem call_iff {id name v s t} :
    Flow.Runs machine (call id name) s v t ↔ Called s id name v t := by
  rw [Flow.Linear.runs_iff,call_effect,ClassFieldValue.call_iff]

end JsProof.Test262.ClassFieldValue.ValueFlow
