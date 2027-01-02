import FlowCaseBlockSelect

/-!
Execute the chosen suffix without further selector calls. Each empty
normal completion inherits the current value. An unlabelled break stops
the suffix and becomes normal at the switch boundary.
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
variable {test : Test S A V} {eval : Selector S A V}
  {arm : Arm S B V} {body : B → Action S V} {result : TryFlow.Result V}


def fall (arm : Arm S B V) : List (Clause A B) → V → Code S (TryFlow.Result V)
  | [],prior => .done (.normal (some prior))
  | (_,b)::cs,prior => (arm b).bind fun result =>
    match result with
    | .normal slot => fall arm cs (slot.getD prior)
    | other => .done (TryLoop.discharge prior other)

theorem fall_eq (modeled : Arms arm body) (cs : List (Clause A B)) (prior : V) (s : S) :
    effect (fall arm cs prior) s = CaseBlock.fall body cs prior s := by
  induction cs generalizing prior s with
  | nil => rfl
  | cons hd xs ih =>
    rcases hd with ⟨a,b⟩
    rw [fall,sequence,modeled,CaseBlock.fall]
    apply continue_eq
    rintro ⟨r,t⟩
    cases r with
    | normal => exact ih _ _
    | _ => rfl

theorem fall_iff (modeled : Arms arm body) :
    Trace (fall arm cs prior) s result t ↔ Falls body cs prior s (result,t) := by
  rw [Trace,trace_iff,fall_eq modeled,CaseBlock.falls_iff]

def run (undef : V) (test : Test S A V) (arm : Arm S B V) (cs : List (Clause A B)) :=
  (select test cs []).bind fun choice =>
    match choice with
    | .error x => .done (.thrown x)
    | .ok picked => fall arm picked undef

theorem run_eq (tests : Tests test eval) (arms : Arms arm body)
    (cs : List (Clause A B)) (undef : V) (s : S) :
    effect (run undef test arm cs) s = CaseBlock.run undef eval body cs s := by
  rw [run,sequence,select_eq tests,CaseBlock.run]
  apply continue_eq
  rintro ⟨choice,t⟩
  cases choice with
  | error => rfl
  | ok => exact fall_eq arms _ _ _

theorem run_iff (tests : Tests test eval) (arms : Arms arm body) :
    Trace (run undef test arm cs) s result t ↔
      CaseBlock.Execution undef eval body cs s (result,t) := by
  rw [Trace,trace_iff,run_eq tests arms,CaseBlock.run_iff]

theorem no_body {a : A} {b : B} {v : V} (h : Trace (test a) s (.error v) t) :
    Trace (run undef test arm ((some a,b)::cs)) s (.thrown v) t := by
  rw [run,AnnexEvalComposition.bind_iff]
  refine ⟨.error v,t,?_,AnnexEvalComposition.done_iff.mpr ⟨rfl,rfl⟩⟩
  rw [select,AnnexEvalComposition.bind_iff]
  exact ⟨_,_,h,AnnexEvalComposition.done_iff.mpr ⟨rfl,rfl⟩⟩

theorem break_exit {a : A} {b : B} {slot : Option V} {u : S}
    (yes : Trace (test a) s (.ok true) t)
    (stop : Trace (arm b) t (.stop none slot) u) :
    Trace (run undef test arm ((some a,b)::cs)) s (.normal (some (slot.getD undef))) u := by
  rw [run,AnnexEvalComposition.bind_iff]
  refine ⟨_,_,matched yes,?_⟩
  change Trace (fall arm ((some a,b)::cs) undef) t _ _
  rw [fall,AnnexEvalComposition.bind_iff]
  exact ⟨_,_,stop,AnnexEvalComposition.done_iff.mpr ⟨rfl,rfl⟩⟩

end JsProof.Test262.CaseBlockComposition
