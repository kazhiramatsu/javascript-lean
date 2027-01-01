import FlowClassLineageCreate

/-! Allocate the arguments object after creating the receiver,
    and run body writes in the heap left by the preceding initializer. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectLineage.LineageFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (Brand)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)

def argumentObject (vs : List V) : Code V :=
  object { prototype := objectParent
           properties := (Assign.lengthKey,.data (num vs.length) true false true) ::
             Arrays.cells 0 (vs.map some) }

theorem argument_object (vs h) :
    effect (argumentObject vs) h = some (argumentsObject h vs) := by rfl

def locate (name : String) : List String → List V → Code V
  | [],_ => .read fun h => fetch (lookup h name) .done
  | x::xs,vs =>
    if x == name then .done (vs.head?.getD .undef)
    else .read fun _ => locate name xs vs.tail

theorem locate_effect (name ps vs h) :
    Reads h (locate name ps vs) (localValue h name ps vs) := by
  induction ps generalizing vs with
  | nil =>
    rw [Reads,locate,effect,localValue]
    cases lookup h name <;> rfl
  | cons x xs ih =>
    rw [locate,localValue]
    cases x == name with
    | false => exact ih _
    | true => rfl

def save (x : String) (v : V) : Code Unit :=
  .read fun h => insist (lookup h x).isSome <| .write (put h x v) (.done ())

theorem save_effect (x v h) : effect (save x v) h = (assign h x v).map receipt := by
  rw [save,effect,assign]
  cases (lookup h x).isSome <;> rfl

def initOne (f : Frame) : Init → Code Unit
  | .copy field x =>
    (locate x f.params f.args).bind fun v => store f.self (key field) v
  | .args field => store f.self (key field) f.arguments
  | .reader p =>
    (closure (.reader p)).bind fun fn => store f.self (key "valueOf") fn
  | .capture field x =>
    (locate x f.params f.args).bind fun v =>
    (closure (.captured v)).bind fun fn => store f.self (key field) fn
  | .note dest =>
    (get false (.object f.self)).bind fun
      | .normal v => save dest v
      | _ => .blocked "prototype query failed"

theorem initialize_effect (f item h) :
    effect (initOne f item) h = (initField f h item).map receipt := by
  cases item with
  | copy field x =>
    have found := locate_effect x f.params f.args h
    unfold Reads at found
    rw [initOne,sequence,found,initField]
    cases localValue h x f.params f.args with
    | none => rfl
    | some v => exact stored f.self (key field) v h
  | args field => exact stored f.self (key field) f.arguments h
  | reader p =>
    rw [initOne,sequence,closure_effect,initField]
    exact stored _ _ _ _
  | capture field x =>
    have found := locate_effect x f.params f.args h
    unfold Reads at found
    rw [initOne,sequence,found,initField]
    cases localValue h x f.params f.args with
    | none => rfl
    | some v =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,closure_effect]
      exact stored _ _ _ _
  | note dest =>
    rw [initOne,sequence,get_effect,initField]
    cases query h false (.object f.self) with
    | none => rfl
    | some p =>
      rcases p with ⟨answer,t⟩
      cases answer with
      | normal v => exact save_effect dest v t
      | _ => rfl

def body (f : Frame) := Flow.Series.compile (initOne f)

theorem body_effect (f items h) :
    effect (body f items) h = (runInits f h items).map receipt :=
  Flow.Linear.Commands.series (run := initField f) (walk := runInits f)
    (initialize_effect f) (fun _ => rfl) (fun _ _ _ => rfl) _ _

end JsProof.Test262.ObjectLineage.LineageFlow
