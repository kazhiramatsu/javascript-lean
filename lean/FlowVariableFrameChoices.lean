import FlowVariableFrameSlots

/-!
Bitwise conjunction is eager. Even a false left operand evaluates
the right-hand assignment, so its updated slot reaches the result.
The missing identifier must fail before its left-hand write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.VariableFrameComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key)
open Values (Text)
open GeneratorMeta (V key ascii num flag truth)
open VariableFrame (x y z other stringValue conditional Choices Pair Round Chain Selection)
open FunctionResolutionComposition (fill fill_eq self self_eq accessing)
open EvalObject (put put_eq)
variable {p : VariableFrame.Program} {strict : Bool} {g t : Object} {v : V}

def eager (left : Bool) (right : Code Object Bool) : Code Object Bool :=
  right.bind fun b => .done (left && b)

theorem eager_eq {right : Code Object Bool} {rhs : Object → Option (Bool × Object)}
    (ok : ∀ g, effect right g = rhs g) (left g) :
    effect (eager left right) g = VariableFrame.andThen left rhs g := by
  rw [eager,sequence,ok,VariableFrame.andThen]
  cases rhs g with
  | none => rfl
  | some pair => cases pair; rfl

theorem even_false {right : Code Object Bool} (b : Bool) (ran : Trace right g b t) :
    Trace (eager false right) g false t :=
  bind_iff.mpr ⟨_,_,ran,done_iff.mpr ⟨rfl,rfl⟩⟩

def comparePrior (p : Choices) : Code Object Bool :=
  (load "__y").bind fun a =>
    eager (!GeneratorMeta.strict a (stringValue p.expectY)) <|
      (load "__z").bind fun b => .done (!GeneratorMeta.strict b (num p.expectZ))

theorem prior_eq (p g) : effect (comparePrior p) g = VariableFrame.comparePrior p g := by
  rw [comparePrior,accessing (load_eq ..),VariableFrame.comparePrior]
  apply continue_eq
  intro a
  apply eager_eq
  intro t
  rw [accessing (load_eq ..)]
  rfl

def last (p : Choices) : Code Object Bool :=
  (load "__y").bind fun read =>
    eager (!truth read) <|
      (put z (stringValue p.last)).bind fun _ => .done (!truth (stringValue p.last))

theorem last_eq (p g) : effect (last p) g = VariableFrame.compareLast p g := by
  rw [last,accessing (load_eq ..),VariableFrame.compareLast]
  apply continue_eq
  intro a
  apply eager_eq
  intro t
  rw [resume,put_eq]
  rfl

theorem overwrite (p : Choices) :
    Trace (last p) (VariableFrame.late p.first) false (VariableFrame.late p.last) :=
  trace_iff.mpr ((last_eq ..).trans (VariableFrame.final_overwrite p))

def choices (p : Choices) : Code Object Unit :=
  (first p).bind fun _ =>
    (self other).bind fun
    | .thrown e => require (e = VariableHoist.reference) <|
      (comparePrior p).bind fun
      | false => (setAfter p).bind fun _ =>
        (last p).bind fun
        | false => .done ()
        | true => .blocked "last comparison failed"
      | true => .blocked "prior comparison failed"
    | _ => .blocked "expected reference error"

theorem choices_eq (p) : store (choices p) {} = VariableFrame.runChoices p := by
  rw [choices,VariableFrame.runChoices]
  apply store_after (first_eq p)
  intro g
  apply store_on (self_eq ..)
  intro result t
  cases result with
  | thrown e =>
    dsimp only
    rw [store_require]
    apply continue_eq; intro _
    apply store_on (prior_eq ..)
    intro mismatch u
    cases mismatch
    · apply store_after (after_eq ..)
      intro w
      apply store_on (last_eq ..)
      intro mismatch v
      cases mismatch <;> rfl
    · rfl
  | _ => rfl

end JsProof.Test262.VariableFrameComposition
