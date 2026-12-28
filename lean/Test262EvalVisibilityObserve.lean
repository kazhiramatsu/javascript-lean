import Test262EvalVisibilityWrite

/-!
Post-eval callers run in their original scope chain. Comparing the inner and global values requires two independent environment searches. The guarded indirect Script checks absence before and after evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalVisibility
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)
open AnnexEval (Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self allowed permit)
open Objects.Properties (Fields Applied)
open AsyncFromSync (booleanToken endObject)
open Objects.Compound
open EvalPreflight (Destination)
open EvalCells (Store Heap Scope inside top nested enter localId localFrame outer evalId root
  FunctionBody readValue absent context gate destination owner instantiate writeVar)

def typeOf (s : Store) (chain : Scope) (x : String) (r : Env.Record) : Option V :=
  if absent s chain x then some (str "undefined") else do
    let v ← readValue s chain r x
    AnnexEval.evaluate s.script v .functionType

theorem unresolved {s chain x r} (miss : Env.Resolves (context x) s.heap chain (.normal none,s.heap)) :
    typeOf s chain x r = some (str "undefined") := by
  rw [typeOf,ite_eq_left (EvalCells.absent_iff.mpr miss)]

theorem defined {s chain x r} (hit : typeOf s chain x r = some (str "function")) :
    ∃ v, readValue s chain r x = some v ∧
      AnnexEval.evaluate s.script v .functionType = some (str "function") := by
  rw [typeOf] at hit
  cases h : absent s chain x with
  | true =>
    rw [ite_eq_left h] at hit
    exact False.elim ((by decide : str "undefined" ≠ str "function") (Option.some.inj hit))
  | false =>
    rw [h] at hit
    exact unpack hit

def compare (s : Store) (direct : Bool) (x : String) (a b : Text) : Option Heap := do
  let inner ← typeOf s inside x (if direct then localFrame else root)
  let u ← s.publish "typeofInside" inner
  guard (readValue u top root "typeofInside" = some (.primitive (.text a)))
  guard (typeOf u top x root = some (.primitive (.text b)))
  pure u.heap

def nestOwner (strict : Bool) : Env.Record :=
  if strict then .frame outer else localFrame

def Scenario.strict (p : Scenario) (caller : Bool) :=
  (Site.mk caller p.call.direct).strict p.body.directive

def observe (p : Scenario) (caller : Bool) (s : Store) : Option Heap :=
  let x := p.body.name
  match p.test with
  | .compareTypes a b => compare s p.call.direct x a b
  | .privateFn expected => do
    guard (absent s inside x)
    guard (typeOf s inside x localFrame = some (.primitive (.text expected)))
    pure s.heap
  | .nestedVar _ expected _ => do
    guard (readValue s nested (nestOwner (p.strict caller)) x = some (num expected))
    pure s.heap
  | .globalVar _ expected => do
    guard (readValue s inside root x = some (num expected))
    pure s.heap
  | .strictWrite n => do
    guard caller
    let (rhs,h) ← throwWrite s n
    guard (rhs = num n)
    pure h
  | .distinct _ expected finalValue => do
    guard (readValue s inside localFrame x = some (num expected))
    guard (readValue s top root x = some (num finalValue))
    pure s.heap
  | .noLeak => do
    guard (absent s top x)
    pure s.heap

theorem strict_error {p caller s h n} (selected : p.test = .strictWrite n)
    (ok : observe p caller s = some h) :
    caller = true ∧ FailedWrite s n (num n) h := by
  unfold observe at ok
  rw [selected] at ok
  obtain ⟨_,strict,ok⟩ := unpack ok
  obtain ⟨⟨v,t⟩,wrote,ok⟩ := unpack ok
  obtain ⟨_,same,ok⟩ := unpack ok
  cases ok
  cases allowed same
  exact ⟨allowed strict,throwWrite_iff.mp wrote⟩

theorem split_read {p caller s h before inner globalValue}
    (selected : p.test = .distinct before inner globalValue)
    (ok : observe p caller s = some h) :
    readValue s inside localFrame p.body.name = some (num inner) ∧
    readValue s top root p.body.name = some (num globalValue) := by
  unfold observe at ok
  rw [selected] at ok
  obtain ⟨_,a,ok⟩ := unpack ok
  obtain ⟨_,b,_⟩ := unpack ok
  exact ⟨allowed a,allowed b⟩

theorem no_leak {p caller s h} (selected : p.test = .noLeak)
    (ok : observe p caller s = some h) :
    Env.Resolves (context p.body.name) s.heap top (.normal none,s.heap) := by
  unfold observe at ok
  rw [selected] at ok
  obtain ⟨_,a,_⟩ := unpack ok
  exact EvalCells.absent_iff.mp (allowed a)

def run (p : Scenario) (caller : Bool) : Option Heap := do
  let s ← start p
  let (_,u) ← evaluate p.test p.call.direct (p.strict caller) p.body s
  observe p caller u

structure Witness (p : Scenario) (caller : Bool) (s t u : Store) (v : V) (h : Heap) : Prop where
  before : start p = some s
  executed : Evaluated p.test p.call.direct (p.strict caller) p.body s t u v
  observed : observe p caller u = some h

theorem run_iff {p caller h} : run p caller = some h ↔ ∃ s t u v, Witness p caller s t u v h := by
  constructor
  · intro ok
    obtain ⟨s,ready,ok⟩ := unpack ok
    obtain ⟨⟨_,u⟩,ran,ok⟩ := unpack ok
    obtain ⟨_,t,v,done⟩ := evaluate_iff.mp ran
    exact ⟨s,t,u,v,ready,done,ok⟩
  · rintro ⟨s,t,u,v,w⟩
    exact repack w.before (repack (evaluate_iff.mpr ⟨rfl,t,v,w.executed⟩) w.observed)

def works (caller : Bool) (p : Scenario) := (run p caller).isSome
def Observed (caller : Bool) (p : Scenario) := ∃ h s t u v, Witness p caller s t u v h

theorem works_iff {caller p} : works caller p = true ↔ Observed caller p := by
  constructor
  · intro ok
    cases h : run p caller with
    | none => rw [works,h] at ok; cases ok
    | some g => exact ⟨g,run_iff.mp h⟩
  · rintro ⟨g,h⟩
    rw [works,run_iff.mpr h]
    rfl

def check (p : Program) :=
  match p.mode with
  | .both => works false p.test && works true p.test
  | .sloppy => works false p.test
  | .strict => works true p.test

theorem check_iff (p : Program) :
    check p = true ↔ ∀ strict, p.mode.includes strict = true → Observed strict p.test := by
  obtain ⟨mode,test⟩ := p
  cases mode with
  | both =>
    change (works false test && works true test) = true ↔ ∀ b, true = true → Observed b test
    rw [Bool.and_eq_true,works_iff,works_iff]
    exact ⟨fun ⟨a,b⟩ strict _ => by cases strict; exact a; exact b,
      fun h => ⟨h false rfl,h true rfl⟩⟩
  | strict =>
    change works true test = true ↔ ∀ b, b = true → Observed b test
    rw [works_iff]
    exact ⟨fun h _ mode => by cases mode; exact h,fun h => h true rfl⟩
  | sloppy =>
    change works false test = true ↔ ∀ b, (!b) = true → Observed b test
    rw [works_iff]
    exact ⟨fun h b mode => (by cases b; exact h; cases mode),fun h => h false rfl⟩

end JsProof.Test262.EvalVisibility
