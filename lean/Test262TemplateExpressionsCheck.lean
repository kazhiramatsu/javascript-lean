import Test262TemplateExpressionsHole

/-!
Execute all assertions in order. The thrown object must identify
the intrinsic Test262Error constructor via the real prototype walk.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateExpressions
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open StringScripts (World State Member Body invoke call user operations lookup lookup_iff)
open AnnexProperty (allowed permit)

/-- None represents assert.throws(Test262Error,...), whose callback
must throw before its implicit return. A normal completion with any
value fails this check, as does a TypeError. -/
structure Probe where
  literal : Literal Expr
  expected : Option Text
  deriving Lean.ToExpr, Repr

structure Program where
  bindings : List Declaration
  probes : List Probe
  deriving Lean.ToExpr, Repr

def matchesError (t : World) (i : ObjectId) : Bool :=
  match StringScripts.lookup t i (key "constructor") with
  | some (.normal (.object 5),_) => true
  | _ => false

theorem matches_iff {t : World} : matchesError t i = true ↔
    ∃ u, Get StringScripts.getter t i (key "constructor") (.object i) 3 (.normal (.object 5),u) := by
  constructor
  · intro ok
    unfold matchesError at ok
    split at ok
    next u found => exact ⟨u,lookup_iff.mp found⟩
    next => cases ok
  · rintro ⟨u,ok⟩
    rw [matchesError,lookup_iff.mpr ok]; rfl

def observe : Option Text → Outcome State Text → Bool
  | some s,(.normal actual,_) => decide (actual = s)
  | none,(.throwValue (.object i),t) => matchesError t i
  | _,_ => false

inductive Observed : Option Text → Outcome State Text → Prop where
  | returned : Observed (some s) (.normal s,h)
  | error : Get StringScripts.getter t i (key "constructor") (.object i) 3 (.normal (.object 5),u) →
      Observed none (.throwValue (.object i),t)

theorem observed_iff : observe expected out = true ↔ Observed expected out := by
  constructor
  · intro ok
    obtain ⟨c,t⟩ := out
    cases expected <;> cases c <;> try cases ok
    · rename_i v
      cases v with
      | object i =>
        obtain ⟨_,found⟩ := matches_iff.mp ok
        exact .error found
      | _ => cases ok
    · unfold observe at ok
      cases of_decide_eq_true ok
      exact .returned
  · intro ok
    cases ok with
    | returned => exact decide_eq_true rfl
    | error found => exact matches_iff.mpr ⟨_,found⟩

def run (h : World) : List Probe → Option World
  | [] => some h
  | p::rest => do
    let r ← render p.literal h
    guard (observe p.expected r)
    run r.2 rest

inductive Runs : List Probe → World → World → Prop where
  | done : Runs [] h h
  | more : Rendered p.literal h r → Observed p.expected r →
      Runs rest r.2 t → Runs (p::rest) h t

theorem runs_iff : run h ps = some t ↔ Runs ps h t := by
  constructor
  · intro ok
    induction ps generalizing h with
    | nil => cases ok; exact .done
    | cons p ps ih =>
      obtain ⟨_,done,ok⟩ := unpack ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      exact .more (render_iff.mp done) (observed_iff.mp (allowed hit)) (ih ok)
  · intro ok
    induction ok with
    | done => rfl
    | more render obs _ ih =>
      rw [run,render_iff.mpr render]
      dsimp only [Bind.bind,Option.bind]
      rw [observed_iff.mpr obs]; exact ih

def execute (p : Program) := do
  let h ← setup StringScripts.initial p.bindings
  run h p.probes

def check (p : Program) := !p.probes.isEmpty && (execute p).isSome

def Effects (p : Program) :=
  p.probes ≠ [] ∧ ∃ h t, Declared p.bindings StringScripts.initial h ∧ Runs p.probes h t

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨someProbes,ok⟩
    refine ⟨?_,?_⟩
    · intro h
      rw [h] at someProbes; cases someProbes
    · cases done : execute p with
      | none => rw [done] at ok; cases ok
      | some t =>
        obtain ⟨h,beginning,observations⟩ := unpack done
        exact ⟨h,t,setup_iff.mp beginning,runs_iff.mp observations⟩
  · rintro ⟨probes,h,t,start,steps⟩
    constructor
    · cases ps : p.probes with
      | nil => exact False.elim (probes ps)
      | cons => rfl
    · have hit : execute p = some t := repack (setup_iff.mpr start) (runs_iff.mpr steps)
      rw [hit]; rfl

end JsProof.Test262.TemplateExpressions
