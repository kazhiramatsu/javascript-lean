import FlowKeyedResumeSlots

/-!
Validation observes only the receiver's generator slots, the expected
brand and the reentrancy flag. The suspended body is unavailable on either
denial or completion. The argument may be an iterator distinct from the
object on which the method was resolved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedResumeComposition
open Values Objects Flow.Linear KeyedResume
open GeneratorMeta (V key)
open KeyedIterator (Iterator State View iterProto nextId method)
open KeyedTable (Brand bound)
open KeyedIteratorComposition (data ask ask_eq)
open Generator (Phase Located Valid)
open KeyedGate (Trace)
variable {s t : State} {x : String} {i id : ObjectId} {v : V} {r : Receiver}
  {b : Brand} {g : Located Iterator} {out : Objects.Completion V} {form : Option View}
  {p : KeyedResume.Program} {a : Action} {xs ys : List Action} {strict : Bool}


variable {B C S A : Type} [DecidableEq B]

def examine (lookup : S → ObjectId → Generator.Slots B C) (brand : B) (v : V) :
    Code S (Objects.Completion (Located C)) :=
  match v with
  | .object i =>
    .read fun s =>
    match lookup s i with
    | .present actual phase context =>
      if actual = brand ∧ phase ≠ .executing then .done (.normal ⟨i,phase,context⟩)
      else .done .typeError
    | _ => .done .typeError
  | _ => .done .typeError

theorem examine_eq (lookup : S → ObjectId → Generator.Slots B C) (brand : B) (v : V) (s : S) :
    effect (examine lookup brand v) s = some (Generator.validate (lookup s) brand v,s) := by
  cases v with
  | object i =>
    unfold examine
    rw [effect,Generator.validate]
    cases lookup s i with
    | present =>
      dsimp only
      split <;> rfl
    | _ => rfl
  | _ => rfl

def enter (lookup : S → ObjectId → Generator.Slots B C) (brand : B) (v : V)
    (done start : Located C → Code S (Objects.Completion A)) :
    Code S (Objects.Completion A) :=
  (examine lookup brand v).bind fun
    | .typeError => .done .typeError
    | .throwValue _ => .blocked "unsupported internal slot completion"
    | .normal g => if g.phase = .completed then done g else start g

theorem enter_eq (ops : Generator.Steps B C S A) (brand : B) (v : V) (s : S)
    (done start : Located C → Code S (Objects.Completion A))
    (finish : ∀ g, effect (done g) s = ops.done s g)
    (beginBody : ∀ g, effect (start g) s = ops.start s g) :
    effect (enter ops.slot brand v done start) s = Generator.resume ops s brand v := by
  rw [enter,Flow.Linear.sequence,examine_eq,Generator.resume]
  dsimp only [Bind.bind,Option.bind]
  cases Generator.validate (ops.slot s) brand v with
  | normal g =>
    dsimp only
    split
    · exact finish g
    · exact beginBody g
  | _ => rfl

end JsProof.Test262.KeyedResumeComposition
