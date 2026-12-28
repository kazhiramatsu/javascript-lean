import Test262EvalPreflightParse
import Test262EvalPreflightState

/-!
Declaration failure allocates a new error without installing any earlier or later declaration. After the eval result is delivered the surrounding catch may separately assign that same object. Private successes leave the outer heap untouched.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalPreflight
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

def Scenario.destination (p : Scenario) (caller : Bool) :=
  if (Site.mk caller p.call.direct).strict p.body.directive then
    Destination.privateEval else .global

def Scenario.expect (p : Scenario) (caller : Bool) :=
  match p.shell with
  | .letX _ => Verdict.ready (p.destination caller)
  | .localThrow | .globalCatch => .syntaxError
  | _ => .typeError

def value (directive : Bool) : V := if directive then str "use strict" else .undef

def mark (s : State) (x : String) (v : V) : Option Object := do
  let g ← LexicalDynamic.put s.globalObj (key x) v
  guard (g.own (key x) = some (.data v true true false))
  pure g

def reported (s : State) (v : V) (e : ErrorKind) : Option Unit :=
  guard (details e v s = some true)

/-- Certify the observed checks and the final projected global, including
error identity for catches and the absence of declarations on both sides. -/
def observe (p : Scenario) (caller : Bool) (s : State) (c : EvalResult.Completion) (t : State) :
    Option Object := do
  guard (t.outer = s.outer)
  guard (t.globalObj.own (key "NaN") = some nan)
  if p.shell.sealed then do
    guard (!t.globalObj.extensible)
    guard (t.globalObj.own (key "nonExtensible") = some (.data (.primitive (.flag true)) true true false))
  match p.shell with
  | .letX _ => do
    let dest := p.destination caller
    guard (c = .normal (value p.body.directive))
    guard (t.creation = some (dest,"x",.undef))
    match dest with
    | .global => do
      guard (t.globalObj.own (key "x") = some (.fresh .undef))
      pure t.globalObj
    | .privateEval => do
      guard (t.globalObj = s.globalObj)
      pure t.globalObj
    | .caller => none
  | sh => do
    let .thrown v := c | none
    guard (t.globalObj = s.globalObj)
    guard (t.creation = none)
    match sh with
    | .untouched _ => do
      reported t v .typeError
      if p.call.direct then
        guard (t.globalObj.own (key "shouldNotBeDefined") = none)
      else do
        guard (t.globalObj.own (key "shouldNotBeDefined1") = none)
        guard (t.globalObj.own (key "shouldNotBeDefined2") = none)
      pure t.globalObj
    | .catchType _ => do
      let g ← mark t "error" v
      reported t v .typeError
      pure g
    | .helperType _ => do
      reported t v .typeError
      pure t.globalObj
    | .localThrow => do
      reported t v .syntaxError
      pure t.globalObj
    | .globalCatch => do
      let g ← mark t "caught" v
      guard (v ≠ .undef)
      reported t v .syntaxError
      pure g
    | .letX _ => none

def Scenario.strict (p : Scenario) (caller : Bool) :=
  (Site.mk caller p.call.direct).strict p.body.directive

def Scenario.gate (p : Scenario) (caller : Bool) (s : State) :=
  code p.call.direct (p.strict caller) p.shell.place p.body s

def Scenario.execute (p : Scenario) (caller : Bool) (s : State) :=
  evaluate p.shell.place p.call.direct (p.strict caller) p.body s

def run (caller : Bool) (p : Scenario) : Option Object := do
  let s ← enter p.shell
  guard (p.gate caller s = p.expect caller)
  let (c,t) ← p.execute caller s
  observe p caller s (EvalResult.transfer c) t

structure Witness (caller : Bool) (p : Scenario) (g : Object)
    (s : State) (c : EvalResult.Completion) (t : State) : Prop where
  entered : enter p.shell = some s
  decision : p.gate caller s = p.expect caller
  effect : p.execute caller s = some (c,t)
  checked : observe p caller s (EvalResult.transfer c) t = some g

theorem run_iff {caller p g} : run caller p = some g ↔ ∃ s c t, Witness caller p g s c t := by
  constructor
  · intro ok
    obtain ⟨s,entered,ok⟩ := unpack ok
    obtain ⟨_,gate,ok⟩ := unpack ok
    obtain ⟨⟨c,t⟩,effect,ok⟩ := unpack ok
    exact ⟨s,c,t,entered,ScopeEval.allowed gate,effect,ok⟩
  · rintro ⟨s,c,t,w⟩
    exact repack w.entered (repack (show guard (p.gate caller s = p.expect caller) = some ()
      by simp [guard,w.decision]) (repack w.effect w.checked))

theorem Witness.no_declarations {caller p g s c t} (w : Witness caller p g s c t)
    {e : ErrorKind} (failed : p.expect caller = e.verdict) :
    t.globalObj = s.globalObj ∧ t.outer = s.outer ∧ t.creation = s.creation ∧
      ∃ i, c = .thrown (.object i) ∧ s.world.heap.node i = none ∧
        t.world.heap.node i = some e.instanceObject := by
  have cause := w.decision.trans failed
  obtain ⟨ran,same,cells,trace⟩ := abort cause
  have eq := Option.some.inj (w.effect.symm.trans ran)
  obtain ⟨i,exception,fresh,obj,_⟩ := failure_heap e s
  obtain ⟨hc,ht⟩ := Prod.mk.inj eq
  exact ⟨ht ▸ same,ht ▸ cells,ht ▸ trace,i,hc.trans exception,fresh,ht ▸ obj⟩

theorem Witness.installed {caller p g s c t} (w : Witness caller p g s c t)
    {dest} (ready : p.expect caller = .ready dest) :
    c = (if p.body.directive then .normal (str "use strict") else .empty) ∧
    t.outer = s.outer ∧ t.creation = some (dest,"x",.undef) ∧
    (dest = .privateEval → t.globalObj = s.globalObj) ∧
    (dest = .global → t.globalObj.own (key "x") = some (.fresh .undef) ∧
      ∀ k, k ≠ key "x" → t.globalObj.own k = s.globalObj.own k) := by
  have ran := w.effect
  have cause := w.decision.trans ready
  unfold Scenario.execute evaluate at ran
  unfold Scenario.gate at cause
  rw [cause] at ran
  obtain ⟨_,_,ran⟩ := unpack ran
  obtain ⟨h,got,ran⟩ := unpack ran
  cases ran
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · rintro rfl
    cases got
    rfl
  · rintro rfl
    obtain ⟨_,missing,installed⟩ := unpack got
    have missing := ScopeEval.allowed missing
    rw [LexicalDynamic.declare,missing] at installed
    cases ext : s.globalObj.extensible <;> rw [ext] at installed <;> cases installed
    exact ⟨Object.own_put ..,fun _ ne => Object.own_put_other s.globalObj ne _⟩

def works (caller : Bool) (p : Scenario) := (run caller p).isSome
def Observed (caller : Bool) (p : Scenario) := ∃ g s c t, Witness caller p g s c t

theorem works_iff {caller p} : works caller p = true ↔ Observed caller p := by
  constructor
  · intro ok
    cases h : run caller p with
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

end JsProof.Test262.EvalPreflight
