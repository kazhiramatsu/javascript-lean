import Test262JSONStringProxyWorld

/-! Every successful comparison or caught TypeError passes the actual
post-call heap to the next statement. No handler body in this fragment
creates, revokes or mutates another proxy. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONStringProxy
open Values (Text)
open JSONStringify (Args)
open JSONStringValue (Term)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

inductive Goal where
  | text (value : Text)
  | typeError
  deriving Repr, Lean.ToExpr

inductive Statement where
  | make (name : String) (arg : Term) (style : Style) (form : Form)
  | test (args : Args) (want : Goal)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def step (s : World) : Statement → Option World
  | .make name arg style form => declare s name arg style form
  | .test args want => do
    let (answer,h) ← call s args
    match answer,want with
    | .normal (some text),.text expected =>
      guard (decide (text = expected))
      return {s with heap := h}
    | .typeError,.typeError => return {s with heap := h}
    | _,_ => none

inductive Step (s : World) : Statement → World → Prop where
  | make : Declaration s name arg style form u → Step s (.make name arg style form) u
  | text : Called s args (.normal (some result),h) →
      Step s (.test args (.text result)) {s with heap := h}
  | typeError : Called s args (.typeError,h) →
      Step s (.test args .typeError) {s with heap := h}

theorem stepped {s x t} (ok : step s x = some t) : Step s x t := by
  cases x with
  | make => exact .make (declared ok)
  | test a goal =>
    rw [step] at ok
    obtain ⟨⟨answer,h⟩,ran,ok⟩ := bind_some_iff.mp ok
    cases answer with
    | throwValue => cases goal <;> cases ok
    | typeError => cases goal <;> cases ok; exact .typeError (called ran)
    | normal item =>
      cases item with
      | none => cases goal <;> cases ok
      | some value =>
        cases goal with
        | typeError => cases ok
        | text expected =>
          obtain ⟨_,eq,last⟩ := bind_some_iff.mp ok
          have matchText := of_decide_eq_true (acceptedGuard eq)
          cases last
          cases matchText
          exact .text (called ran)

def run (s : World) : Program → Option World
  | [] => some s
  | x::xs => do run (← step s x) xs

inductive Sequence : World → Program → World → Prop where
  | nil : Sequence s [] s
  | cons : Step s x t → Sequence t xs u → Sequence s (x::xs) u

theorem executed {s p t} (ok : run s p = some t) : Sequence s p t := by
  induction p generalizing s with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    rw [run] at ok
    obtain ⟨u,first,rest⟩ := bind_some_iff.mp ok
    exact .cons (stepped first) (ih rest)

def check (p : Program) := (run initial p).isSome
def Verified (p : Program) := ∃ t, Sequence initial p t

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases r : run initial p with
  | none => rw [r] at ok; cases ok
  | some t => exact ⟨t,executed r⟩

end JsProof.Test262.JSONStringProxy
