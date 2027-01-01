import FlowDynamicActiveRequest
import FlowDynamicDormantCommand
import Test262DynamicLiteral

/-!
Declaration execution, ImportCall and object-environment assertions
share a single state. Invalid wrappers and failed assertions block the
trace. The same script machine handles evaluation and phased imports.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicActiveComposition
open DynamicActive (Argument Batch Request Tasks)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

open DynamicActive (Form Comparison Target Snapshot)
open DynamicDormant (Env initial prelude environment)
abbrev Mode := DynamicDormant.Host Batch

def compare (name : String) (wanted : Target) : Code Env Comparison :=
  .read fun _ => fetch (DynamicActive.binding name) fun actual =>
    .read fun _ => fetch wanted.reference fun expected =>
      .done ⟨actual,expected⟩

def assertions : Form → Code Env (List Comparison)
  | .withRequest method ctor =>
    insist (DynamicActive.outside "assert" && DynamicActive.outside "Promise") <|
      (compare "then" method).bind fun first =>
        if !first.correct then .done [first]
        else (compare "constructor" ctor).bind fun second => .done [first,second]
  | _ => .done []

theorem assertions_eq (form : Form) (env : Env) (s : Batch) :
    effect (assertions form) (env,s) = form.tests.map (fun cs => (cs,env,s)) := by
  cases form with
  | withRequest method ctor => cases method <;> cases ctor <;> rfl
  | _ => rfl

def start (host : Mode) (strict duplicate : Bool) (expr : DynamicDormant.Request)
    (call : Code Env Nat) : Code Env Unit :=
  (DynamicDormantComposition.compile host (prelude strict duplicate)).bind fun _ =>
    call.bind fun id =>
      .read fun (env,s) =>
        .write ({env with completion := some (.promise id),entered := env.entered ++ [expr]},s)
          (.done ())

def evaluate (host : Mode) (strict duplicate : Bool) (expr : DynamicDormant.Request) :=
  DynamicDormant.execute host (initial strict) {}
    (prelude strict duplicate ++ [.evaluate expr])

def Realizes (host : Mode) (expr : DynamicDormant.Request) (call : Code Env Nat) : Prop :=
  ∀ (env : Env) (s : Batch),
    effect call (env,s) = (host expr s).map (fun r => (r.1,env,r.2))

variable {host : Mode} {expr : DynamicDormant.Request} {call : Code Env Nat}

theorem start_eq (valid : Realizes host expr call) (strict dup : Bool) :
    effect (start host strict dup expr call) (initial strict,{}) =
      (evaluate host strict dup expr).map (Prod.mk ()) := by
  have created : DynamicDormant.execute host (initial strict) {} (prelude strict dup) =
      some (environment strict dup,{}) := by cases dup <;> rfl
  rw [start,Flow.Linear.sequence,DynamicDormantComposition.compile_eq,created,evaluate,
    DynamicDormant.direct]
  change effect (call.bind _) (environment strict dup,{}) = _
  rw [Flow.Linear.sequence,valid]
  rcases host expr {} with _|⟨id,s⟩
  · rfl
  · cases dup <;> rfl

def script (host : Mode) (strict duplicate : Bool) (form : Form)
    (expr : DynamicDormant.Request) (call : Code Env Nat) : Code Env Snapshot :=
  insist (form.enabled strict) <|
    (start host strict duplicate expr call).bind fun _ =>
      (assertions form).bind fun cs =>
        insist (cs.all Comparison.correct) <|
          .read fun (env,s) => .done ⟨env,s,cs,form.finish env⟩

def result (host : Mode) (strict dup : Bool) (form : Form)
    (expr : DynamicDormant.Request) : Option Snapshot := do
  guard (form.enabled strict)
  let (env,s) ← evaluate host strict dup expr
  let cs ← form.tests
  guard (cs.all Comparison.correct)
  return ⟨env,s,cs,form.finish env⟩

theorem script_eq (valid : Realizes host expr call) (strict dup : Bool) (form : Form) :
    effect (script host strict dup form expr call) (initial strict,{}) =
      (result host strict dup form expr).map (fun r => (r,r.declarations,r.batch)) := by
  rw [script,result]
  cases form.enabled strict with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,Flow.Linear.sequence,start_eq valid]
    rcases evaluate host strict dup expr with _|⟨env,s⟩
    · rfl
    · change effect ((assertions form).bind _) (env,s) = _
      rw [Flow.Linear.sequence,assertions_eq]
      cases form.tests with
      | none => rfl
      | some cs =>
        let r := Snapshot.mk env s cs (form.finish env)
        change effect (insist (cs.all Comparison.correct) (.read _)) (env,s) =
          ((guard (cs.all Comparison.correct) : Option Unit) >>= fun _ => some r).map
            (fun u => (u,u.declarations,u.batch))
        cases cs.all Comparison.correct <;> rfl

def Trace (strict : Bool) (body : Code Env Snapshot) (r : Snapshot) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start body (initial strict,{}))
    (Flow.VM.start (.done r) (r.declarations,r.batch))

theorem trace_iff (valid : Realizes host expr call) {strict dup : Bool} {form : Form} {r : Snapshot} :
    Trace strict (script host strict dup form expr call) r ↔
    result host strict dup form expr = some r := by
  rw [Trace,Flow.Linear.trace_iff,script_eq valid]
  cases result host strict dup form expr with
  | none => exact ⟨fun bad => (nomatch bad), fun bad => (nomatch bad)⟩
  | some u => constructor <;> intro eq <;> cases eq <;> rfl

def ordinary (p : DynamicActive.Program) (strict : Bool) :=
  script DynamicActive.ordinary strict p.duplicate p.form (.evaluation p.expr) (issue p.expr)

theorem ordinary_iff {p : DynamicActive.Program} {strict : Bool} {r : Snapshot} :
    Trace strict (ordinary p strict) r ↔ p.script strict = some r := by
  have valid : Realizes DynamicActive.ordinary (.evaluation p.expr) (issue p.expr) := by
    intro env s
    rw [issue_eq,DynamicActive.ordinary,DynamicActive.scheduled]
    rfl
  exact trace_iff valid

variable {phase : DynamicLiteral.Phase}

def literal (p : DynamicLiteral.Program phase) (strict : Bool) :=
  script DynamicLiteral.issue strict p.duplicate p.form (phase.request p.specifier)
    (capability (.literal p.specifier) false)

theorem literal_iff {p : DynamicLiteral.Program phase} {strict : Bool} {r : Snapshot} :
    Trace strict (literal p strict) r ↔ p.script strict = some r := by
  have valid : Realizes DynamicLiteral.issue (phase.request p.specifier)
      (capability (.literal p.specifier) false) := by
    intro env s
    rw [capability_eq]
    cases phase <;> rfl
  exact trace_iff valid

end JsProof.Test262.DynamicActiveComposition
