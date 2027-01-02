import FlowAnnexEvalCells
import Test262TrySwitchDispatch

/-!
Case selection in an arbitrary store. Save the default suffix, keep
evaluating later selectors in order and stop on a match or throw.
The selector implementation supplies a VM plan and an equation for each
selector, including the updated store on exceptional completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CaseBlockComposition
open Flow.Linear
open AnnexEvalComposition (Trace)
open CaseBlock (Clause Selector Selected Falls)
open TryFlow (Result Action)
variable {S A B V : Type} {s t : S}
  {cs fb : List (Clause A B)} {undef prior : V}


abbrev Test (S A V : Type) := A → Code S (Except V Bool)
abbrev Arm (S B V : Type) := B → Code S (TryFlow.Result V)

def select (test : Test S A V) :
    List (Clause A B) → List (Clause A B) → Code S (Except V (List (Clause A B)))
  | [],fallback => .done (.ok fallback)
  | (none,b)::xs,_ => select test xs ((none,b)::xs)
  | (some a,b)::xs,fallback => (test a).bind fun result =>
    match result with
    | .error v => .done (.error v)
    | .ok true => .done (.ok ((some a,b)::xs))
    | .ok false => select test xs fallback

def Tests (test : Test S A V) (eval : Selector S A V) :=
  ∀ a s, effect (test a) s = eval a s

def Arms (arm : Arm S B V) (body : B → Action S V) :=
  ∀ b s, effect (arm b) s = body b s

variable {test : Test S A V} {eval : Selector S A V}

theorem select_eq (modeled : Tests test eval)
    (cs fb : List (Clause A B)) (s : S) :
    effect (select test cs fb) s = CaseBlock.select eval cs fb s := by
  induction cs generalizing s fb with
  | nil => rfl
  | cons hd xs ih =>
    rcases hd with ⟨_|a,b⟩
    · exact ih _ _
    · rw [select,sequence,modeled,CaseBlock.select]
      apply continue_eq
      rintro ⟨r,t⟩
      cases r with
      | error => rfl
      | ok hit => cases hit with
        | false => exact ih _ _
        | true => rfl

theorem select_iff (modeled : Tests test eval) {decision} :
    Trace (select test cs fb) s decision t ↔ Selected eval cs fb s (decision,t) := by
  rw [Trace,trace_iff,select_eq modeled,CaseBlock.selected_iff]

theorem defer {b : B} (test : Test S A V) (cs fb : List (Clause A B)) :
    select test ((none,b)::cs) fb = select test cs ((none,b)::cs) := rfl

theorem matched {a : A} {b : B} (h : Trace (test a) s (.ok true) t) :
    Trace (select test ((some a,b)::cs) fb) s (.ok ((some a,b)::cs)) t := by
  rw [select,AnnexEvalComposition.bind_iff]
  exact ⟨_,_,h,AnnexEvalComposition.done_iff.mpr ⟨rfl,rfl⟩⟩

end JsProof.Test262.CaseBlockComposition
