import FlowEvalScopesQuery
import Test262EvalScopesShadow

/-!
Routine, inner function, catch and with environments. A catch
assignment resolves the location in the caller's function frame while
the exception binding remains in a newer record. A function alias is
installed only after resolving the original eval function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalScopesComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str flag)
open Objects.Compound
open EvalScopes (State context evaluator)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
variable {s t u : State} {caller direct strict : Bool} {text : Text}
  {v : V} {name : String}
open EvalScopes (Query Route)
variable {kind : Route} {q : Query}
open EvalScopes (Source LabelTest labelled literal assertion testcase)
variable {p : LabelTest}


def bound (caller : Bool) (name : String) (v : V) : Code State Unit :=
  (load caller name).bind fun actual => require (actual = v) (.done ())

theorem bound_eq (caller : Bool) (name : String) (v : V) (s : State) :
    store (bound caller name v) s = EvalScopes.bound s caller name v := by
  rw [bound,EvalScopes.bound]
  apply store_on (load_eq ..)
  intro a t
  rw [store_require]
  rfl

def alias (caller : Bool) (i : Nat) (enabled : Bool) : Code State Unit :=
  if enabled then
    (bound caller "eval" evaluator).bind fun _ => bindCell i "_eval" evaluator
  else .done ()

theorem alias_eq (caller : Bool) (i : Nat) (enabled : Bool) (s : State) :
    store (alias caller i enabled) s = EvalScopes.alias s caller i enabled := by
  cases enabled with
  | false => rfl
  | true =>
    rw [alias,EvalScopes.alias,ite_eq_left rfl,ite_eq_left rfl]
    exact store_after (bound_eq ..) (fun _ => bind_eq ..)

def call (i : Nat) (caller : Bool) : Code State Unit :=
  (modify fun s : State => s.frame i).bind fun _ =>
    modify fun s => {s with receiver := EvalScopes.implicitThis caller}

theorem call_eq (i : Nat) (caller : Bool) (s : State) :
    store (call i caller) s = some (s.call i caller) := rfl

def routine (p : LabelTest) (caller : Bool) : Code State Unit :=
  (bound caller "testcase" testcase).bind fun _ => (call 1 caller).bind fun _ =>
    (alias caller 1 p.query.alias).bind fun _ => bindCell 1 p.key (literal p.initial)

theorem routine_eq (p : LabelTest) (caller : Bool) :
    store (routine p caller) (labelled p) = EvalScopes.routine p caller := by
  rw [routine,EvalScopes.routine]
  apply store_after (bound_eq ..)
  intro g
  rw [store_prefix (call_eq ..)]
  exact store_after (alias_eq ..) (fun _ => bind_eq ..)

def caught (caller : Bool) (p : LabelTest) : Code State Unit :=
  (modify fun s : State => s.frame 2).bind fun _ =>
    (bindCell 2 "e" (str "error")).bind fun _ =>
      .read fun s => heap.lift (fun _ => ())
        (EvalReference.assign (context p.key caller) s.chain (.frame 1) (.done (literal p.inside)))

theorem catch_eq (caller : Bool) (p : LabelTest) (s : State) :
    store (caught caller p) s = EvalScopes.enterCatch s caller p := by
  let c := (s.frame 2).bind 2 "e" (str "error")
  have eq : effect (EvalReference.assign (context p.key caller) c.chain (.frame 1)
      (.done (literal p.inside))) c.heap =
      WithEval.assign (context p.key caller) c.chain (.frame 1)
        (fun heap => some (literal p.inside,heap)) c.heap :=
    EvalReference.assign_eq _ _ _ (.done (literal p.inside)) _
  rw [caught,store_prefix (modify_eq ..),store_prefix (bind_eq ..),store_read,
    Flow.Linear.store,lift_eq,EvalScopes.enterCatch]
  dsimp only [heap,projection]
  rw [eq]
  cases WithEval.assign (context p.key caller) c.chain (.frame 1)
      (fun heap => some (literal p.inside,heap)) c.heap <;> rfl

def lexical (p : LabelTest) (caller : Bool) : Code State Unit :=
  match p.site with
  | .ordinary | .nested => .done ()
  | .function => (call 3 caller).bind fun _ => bindCell 3 p.key (literal p.inside)
  | .catcher => caught caller p
  | .withObject => insist (!caller) ((bindCell 1 "o" EvalScopes.withObject).bind fun _ =>
    modify fun s => {s with chain := EvalScopes.withScope :: s.chain})

theorem lexical_eq (p : LabelTest) (caller : Bool) (s : State) :
    store (lexical p caller) s = EvalScopes.lexical p caller s := by
  rw [lexical,EvalScopes.lexical]
  cases p.site with
  | ordinary | nested | function => rfl
  | catcher => exact catch_eq ..
  | withObject => cases caller <;> rfl

end JsProof.Test262.EvalScopesComposition
