import Test262GlobalLayerCells
import Test262EvalPreflightGate

/-!
ES2025 §16.1.7 for ordinary globals and statically valid declaration lists. All conflicts are checked before installing any names. Lexical conflicts take precedence over a failed CanDeclareGlobalFunction or CanDeclareGlobalVar. The shared EvalPreflight rule accounts for function names subsuming var declarations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalBridge
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)
open GlobalLayer (room reserve pending installed)
open EvalPreflight (Kind Name Definable canVar canFunction)

structure Declarations where
  lexical : List Key := []
  vars : List Name := []
  deriving Lean.ToExpr

def clear (e : Env) (p : Declarations) :=
  p.lexical.all (room e) && p.vars.all (fun n => (find (key n.id) e.locals).isNone)

def NoClash (e : Env) (p : Declarations) :=
  (∀ k ∈ p.lexical, find k e.locals = none ∧
    ∀ d, e.target.own k = some d → d.configurable = true) ∧
  (∀ n ∈ p.vars, find (key n.id) e.locals = none)

theorem clear_iff {e p} : clear e p = true ↔ NoClash e p := by
  rw [clear,Bool.and_eq_true,Values.checked_all,Values.checked_all]
  constructor
  · rintro ⟨lexical,vars⟩
    refine ⟨fun k m => (GlobalLayer.ready ..).mp (lexical k m),?_⟩
    intro n m
    have chk := vars n m
    cases h : find (key n.id) e.locals with
    | none => rfl
    | some _ => rw [h] at chk;cases chk
  · rintro ⟨lexical,vars⟩
    exact ⟨fun k m => (GlobalLayer.ready ..).mpr (lexical k m),
      fun n m => by rw [vars n m];rfl⟩

inductive Failure where
  | syntaxError | typeError
  deriving Repr, DecidableEq, Lean.ToExpr

def preflight (e : Env) (p : Declarations) : Option Failure :=
  if !clear e p then some .syntaxError
  else if p.vars.all (EvalPreflight.allowed e.target) then none
  else some .typeError

def Decision (e : Env) (p : Declarations) : Option Failure → Prop
  | some .syntaxError => ¬ NoClash e p
  | some .typeError => NoClash e p ∧ ¬ Definable e.target p.vars
  | none => NoClash e p ∧ Definable e.target p.vars

theorem preflight_iff {e p out} : preflight e p = out ↔ Decision e p out := by
  cases out with
  | none =>
    rw [Decision,← clear_iff,← EvalPreflight.definable_iff,preflight]
    cases clear e p <;> cases p.vars.all (EvalPreflight.allowed e.target) <;> decide
  | some error =>
    cases error with
    | syntaxError =>
      rw [Decision,← clear_iff,preflight]
      cases clear e p <;> cases p.vars.all (EvalPreflight.allowed e.target) <;> decide
    | typeError =>
      rw [Decision,← clear_iff,← EvalPreflight.definable_iff,preflight]
      cases clear e p <;> cases p.vars.all (EvalPreflight.allowed e.target) <;> decide

abbrev Continue := Env → Option Env

def execute (e : Env) (p : Declarations) (body : Continue) : Option (Option Failure × Env) :=
  match preflight e p with
  | some failure => some (some failure,e)
  | none => (body e).map (none,·)

def Refused (e : Env) (p : Declarations) (failure : Failure) :=
  Decision e p (some failure) ∧
  ∀ body : Continue, execute e p body = some (some failure,e)

theorem refused_iff {e p failure} :
    preflight e p = some failure ↔ Refused e p failure := by
  constructor
  · intro eq
    refine ⟨preflight_iff.mp eq,fun body => ?_⟩
    rw [execute,eq]
  · intro h;exact preflight_iff.mpr h.1

theorem blocked_before_install {e p failure body t} :
    execute e p body = some (some failure,t) ↔ t = e ∧ Refused e p failure := by
  constructor
  · unfold execute
    cases h : preflight e p with
    | some fail => intro eq;cases eq;exact ⟨rfl,refused_iff.mp h⟩
    | none => cases body e <;> intro eq <;> cases eq
  · rintro ⟨rfl,ok⟩;exact ok.2 body

theorem allowed_iff {e p body t} :
    execute e p body = some (none,t) ↔ Decision e p none ∧ body e = some t := by
  rw [← preflight_iff]
  unfold execute
  cases preflight e p with
  | some _ =>
    constructor
    · intro h;cases h
    · intro h;cases h.1
  | none =>
    cases body e <;> constructor
    · intro h;cases h
    · intro h;cases h.2
    · intro h;cases h;exact ⟨rfl,rfl⟩
    · intro h;cases h.2;rfl

end JsProof.Test262.GlobalBridge
