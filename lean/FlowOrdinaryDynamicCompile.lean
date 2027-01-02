import FlowOrdinaryDynamicLaunch

/-!
A syntax error is handled only at a catching site. A successful
construction at that site is not an observed exception. A dynamically
compiled assignment tests the inner directive independently of the
caller's inherited strictness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OrdinaryDynamicComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique declare declare_eq)
open Objects (Object)
open Values (Text)
open GeneratorMeta (V key str ascii)
open FunctionAccess (Mode)
open LexicalDynamic (Frame Generated mapped freshRealm created)
open LexicalDynamicComposition (construct construct_eq generated generated_eq)
open EvalObject (put put_eq)
open OrdinaryDynamic (Report Site Scope assignment nameKey aliasKey required)
variable {A B : Type} {h t u : Object} {s : Site} {caller strict : Bool}
  {p : OrdinaryDynamic.Program} {r : Report} {aliasing : Bool}

def compile (s : Site) (caller directive : Bool) (n : Nat) : Code Object Report :=
  (prepare s).bind fun _ =>
    (construct (s.caller caller) (assignment directive n)).bind fun
    | .error .syntaxError => .read fun g =>
      insist s.expectsSyntax (.done
        {global := g,completion := .undef,caught := some .syntaxError,guards := 1})
    | .error _ => .blocked "unexpected construction failure"
    | .ok f => (launch s caller f).bind fun out =>
      insist (!s.expectsSyntax) (.done out)

theorem compile_eq (s caller directive n) :
    effect (compile s caller directive n) freshRealm =
    (OrdinaryDynamic.compile s caller directive n).map pack := by
  rw [compile,resume,prepare_eq,OrdinaryDynamic.compile,map_enter]
  apply continue_eq;intro h
  rw [sequence,construct_eq]
  cases LexicalDynamic.construct (s.caller caller) (assignment directive n) with
  | error err =>
    cases err <;> first | rfl | (cases s.expectsSyntax <;> rfl)
  | ok f =>
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,launch_eq]
    cases OrdinaryDynamic.launch s caller h f <;> cases s.expectsSyntax <;> rfl

theorem independent (s : Site) (caller other directive n h) :
    effect (construct (s.caller caller) (assignment directive n)) (h : Object) =
    effect (construct (s.caller other) (assignment directive n)) h := by
  rw [construct_eq,construct_eq,OrdinaryDynamic.independent s caller other]

def reject (caller directive : Bool) : Code Object Report :=
  (LexicalDynamicComposition.install "_13_1_41_s" (.object 20)).bind fun _ => .read fun g =>
    insist ((caller || directive) && Runtime.Dynamic.strictReserved "arguments") (.done
      {global := g,completion := .undef,caught := some .syntaxError,guards := 1})

theorem reject_eq (caller directive) :
    effect (reject caller directive) freshRealm =
    (OrdinaryDynamic.rejectName caller directive).map pack := by
  rw [reject,resume,LexicalDynamicComposition.install_eq,OrdinaryDynamic.rejectName]
  cases caller || directive <;> rfl

theorem rejected {directive} :
    Trace (reject caller directive) freshRealm OrdinaryDynamic.bindFailure OrdinaryDynamic.target ↔
      caller = true ∨ directive = true := by
  rw [Trace,trace_iff,reject_eq,← OrdinaryDynamic.name_early]
  constructor
  · cases OrdinaryDynamic.rejectName caller directive with
    | none => intro no;cases no
    | some a => intro ok;cases ok;rfl
  · intro ok;rw [ok];rfl

end JsProof.Test262.OrdinaryDynamicComposition
