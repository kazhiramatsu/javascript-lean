import FlowOptionalSteps

/-!
A prefix can be resumed with any suffix. The final GetValue happens
only once after the last link, so that grouping preserves the receiver.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.ChainFlow.Machine
open GeneratorMeta (V)
open Objects (Heap Outcome)
open Objects.Compound (chain)
open Flow.Linear (effect sequence action)
variable {S I A B C : Type}

def walk (code : Methods S I A) (p : Place) : List (Link I A) → Code S Place
  | [] => .done (.normal p)
  | l :: ls => proceed (link code p l) fun q => walk code q ls

def evaluate (code : Methods S I A) (p : Place) (ls : List (Link I A)) : Code S V :=
  proceed (walk code p ls) (get code)

variable {code : Methods S I A} {ops : Ops S I A}

theorem resume (code : Methods S I A) (p : Place) (ls : List (Link I A))
    (k : Place → Heap S → Option (Outcome S B)) (h : Heap S) :
    chain (effect (walk code p ls) h) k =
      (match ls with
      | [] => k p h
      | l :: tail => chain (effect (link code p l) h)
          (fun q u => chain (effect (walk code q tail) u) k)) := by
  cases ls with
  | nil => rfl
  | cons l tail =>
    rw [walk,joined]
    change _ = chain (effect (link code p l) h) _
    cases effect (link code p l) h with
    | none => rfl
    | some pair => obtain ⟨tag,_⟩ := pair; cases tag <;> rfl

theorem append (code : Methods S I A) (p : Place) (xs ys : List (Link I A)) (h : Heap S) :
    effect (walk code p (xs ++ ys)) h =
      chain (effect (walk code p xs) h) (fun q u => effect (walk code q ys) u) := by
  induction xs generalizing p h with
  | nil => rfl
  | cons l tail ih =>
    rw [List.cons_append,walk,joined,resume]
    change _ = chain (effect (link code p l) h) _
    cases effect (link code p l) h with
    | none => rfl
    | some pair =>
      obtain ⟨tag,u⟩ := pair
      cases tag with
      | normal q => exact ih q u
      | _ => rfl

theorem eval_eq (ok : Implements code ops) (p : Place) (ls : List (Link I A)) (h : Heap S) :
    effect (evaluate code p ls) h = run ops h p ls := by
  induction ls generalizing p h with
  | nil => exact read_eq ok h p
  | cons l tail ih =>
    rw [evaluate,joined,resume,run]
    change chain (effect (link code p l) h) _ = _
    rw [link_eq ok]
    cases step ops h p l with
    | none => rfl
    | some pair =>
      obtain ⟨tag,u⟩ := pair
      cases tag with
      | normal q =>
        have result := ih q u
        rw [evaluate,joined] at result
        exact result
      | _ => rfl

def Traced (code : Methods S I A) (h : Heap S) (p : Place)
    (ls : List (Link I A)) (out : Outcome S V) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (evaluate code p ls) h)
    (Flow.VM.start (.done out.1) out.2)

theorem traced_iff (ok : Implements code ops) {h p ls out} :
    Traced code h p ls out ↔ Runs ops h p ls out := by
  obtain ⟨c,t⟩ := out
  rw [Traced,Flow.Linear.trace_iff,eval_eq ok]
  exact run_iff

theorem Traced.unique {h p ls a b} (x : Traced code h p ls a) (y : Traced code h p ls b) :
    a = b :=
  Option.some.inj ((Flow.Linear.trace_iff.mp x).symm.trans (Flow.Linear.trace_iff.mp y))

end JsProof.Test262.ChainFlow.Machine
