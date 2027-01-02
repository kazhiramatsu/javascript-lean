import FlowLexicalUpdateInc
import FlowClassicForRun
import FlowLinearSnapshot
import Test262LexicalUpdateClassic

/-!
The classic loop handles missing state explicitly. A failed binding
operation cannot turn into a successful final store. A false first
condition bypasses the increment and its exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalUpdateComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open LexicalInit (Site Store Chain)
open LexicalInitComposition (access access_eq reserve install install_eq)
open ForOf.Lexical (Atom num)
open LexicalUpdate (active numeric Computes)
variable {i : Site} {env : Chain} {s t : Store}


open ClassicForComposition (Execution Actions Models execution_iff)
open LexicalUpdate (inside)

def phase {A B : Type} (step : Code Store A) (report : Option (A × Store) → B × Option Store) :
    Code (Option Store) B :=
  .read fun prior =>
    let put := fun out => .write (report out).2 (.done (report out).1)
    match prior with
    | some s => (snapshot s step).bind put
    | none => put none

theorem phase_eq {A B : Type} (step : Code Store A) (report : Option (A × Store) → B × Option Store)
    (prior : Option Store) :
    effect (phase step report) prior = some (report (prior.bind (effect step))) := by
  cases prior with
  | none => rfl
  | some s =>
    rw [phase,effect]
    dsimp only
    rw [sequence,snapshot_eq]
    rfl

def guardReply (limit : Nat) : Option LexicalInit.Outcome →
    Except ForOf.Fault Objects.Value × Option Store
  | some (.ok (.primitive (.number n)),t) =>
    (.ok (.primitive (.flag (n.lt (.ofNat limit)))),some t)
  | _ => (.ok .undef,none)

def incrementReply : Option LexicalInit.Outcome → Except ForOf.Fault Unit × Option Store
  | some (.error (.immutable _),t) => (.error .typeError,some t)
  | some (.ok _,t) => (.ok (),some t)
  | _ => (.ok (),none)

def machine (strict : Bool) (i : Site) (env : Chain) (a limit : Nat) : Actions (Option Store) where
  init := phase (activate i (num a)) fun out => (.ok (),out.map Prod.snd)
  copy := .done (.ok ())
  test := phase (access strict (LexicalInit.bind i true env) .read) (guardReply limit)
  body := .done (.normal none)
  increment := phase (post strict (LexicalInit.bind i true env)) incrementReply

theorem models (strict : Bool) (i : Site) (env : Chain) (a limit : Nat) :
    Models (machine strict i env a limit) (LexicalUpdate.machine strict i env a limit) := by
  refine ⟨?_,fun _ => rfl,?_,fun _ => rfl,?_⟩
  · intro prior
    dsimp only [machine]
    rw [phase_eq]
    cases prior with
    | none => rfl
    | some s =>
      dsimp only [Option.bind]
      rw [store_effect,activate_eq]
      unfold LexicalUpdate.machine
      dsimp only [Option.bind]
      cases LexicalInit.install i (num a) (LexicalInit.reserve i true s) <;> rfl
  · intro prior
    dsimp only [machine]
    rw [phase_eq]
    cases prior with
    | none => rfl
    | some s => dsimp only [Option.bind]; rw [access_eq]; rfl
  · intro prior
    dsimp only [machine]
    rw [phase_eq]
    cases prior with
    | none => rfl
    | some s => dsimp only [Option.bind]; rw [post_eq]; rfl

theorem skipped (strict i env s) {a limit : Nat} (no : inside a limit = false) :
    Execution (machine strict i env a limit) [] 1 (some s)
      ⟨.test,.normal (some .undef),some (active i true (num a) s)⟩ :=
  (execution_iff (models ..)).mpr (LexicalUpdate.skipped strict i env s no)

end JsProof.Test262.LexicalUpdateComposition
