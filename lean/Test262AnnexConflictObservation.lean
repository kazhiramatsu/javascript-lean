import Test262AnnexConflictExecution

/-!
Before and after probes each require a ReferenceError and the exact typeof string. Keep whether probes are inside the eval or surround the call. Outside observations use the restored caller. The last assert.sameValue returns undefined and no abrupt completion escapes the assertion helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexConflict
open AnnexEval (State Home Form Route V)
open Values (Text)
open GeneratorMeta (ascii)
open Objects.Compound

inductive Position where
  | inside | outside
  deriving Lean.ToExpr

structure Probes where
  first : Text
  second : Text
  deriving Lean.ToExpr

structure Case where
  site : Site
  form : Form
  deriving Lean.ToExpr

structure Program where
  route : Route
  position : Position
  sample : Case
  probes : Probes
  deriving Lean.ToExpr

def ready (p : Program) := start p.route.home p.sample.form

def restore (home : Home) (s : State) : State :=
  match home with
  | .global => s
  | .caller => {s with locals := {}}

def first (p : Program) : State :=
  match p.position with
  | .inside => ready p
  | .outside => {}

def last (p : Program) : State :=
  match p.position with
  | .inside => after (ready p)
  | .outside => restore p.route.home (after (ready p))

theorem first_missing (p) : Missing (first p) := by
  unfold first
  cases p.position with
  | inside => exact unbound ..
  | outside => exact fresh

theorem last_missing (p) : Missing (last p) := by
  unfold last
  cases p.position with
  | inside => exact remains (unbound ..)
  | outside =>
    unfold ready
    cases p.route.home
    · unfold start
      cases alternate p.sample.form <;> exact ⟨rfl,rfl,rfl⟩
    · exact remains (unbound ..)

def absenceResult (s : State) : Option Text := do
  let (.normal none,_) ← Env.resolve (TryCatch.context false "f") (exposed s) TryCatch.scopes
    | none
  pure (ascii "undefined")

structure Pair (s : State) (text : Text) : Prop where
  missing : Missing s
  expected : absenceResult s = some text

theorem pair_iff {s text} (ok : Missing s) : Pair s text ↔ text = ascii "undefined" := by
  have yes : absenceResult s = some (ascii "undefined") :=
    GeneratorMeta.repack ok.unresolved rfl
  constructor
  · intro h
    exact Option.some.inj (h.expected.symm.trans yes)
  · rintro rfl
    exact ⟨ok,yes⟩

def check (p : Program) :=
  decide (p.probes.first = ascii "undefined") && decide (p.probes.second = ascii "undefined")

structure Observed (p : Program) : Prop where
  blocked : Conflict .f [⟨p.sample.site.boundary,.f⟩]
  declarations : AnnexEval.Aliases .absent p.route.home true
    (aliases [⟨p.sample.site.boundary,.f⟩] p.sample.form.declarations) {} (ready p)
  before : Pair (first p) p.probes.first
  body : ScopeExecution p.sample.form (ready p) p.sample.site (after (ready p))
  restored : (after (ready p)).globals = (ready p).globals ∧
    (after (ready p)).locals = (ready p).locals
  following : Pair (last p) p.probes.second

theorem check_iff {p} : check p = true ↔ Observed p := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · intro both
    have fence := constrained p.sample.site
    exact ⟨⟨_,.head _,fence,rfl⟩,AnnexEval.bindings_iff.mp (prepared fence ..),
      (pair_iff (first_missing p)).mpr both.1,reached ..,⟨rfl,rfl⟩,
      (pair_iff (last_missing p)).mpr both.2⟩
  · intro ok
    exact ⟨(pair_iff (first_missing p)).mp ok.before,(pair_iff (last_missing p)).mp ok.following⟩

end JsProof.Test262.AnnexConflict
