import Test262GlobalBridgeGate
import Test262GlobalTopBase

/-!
One new Script per host call. Every denied Script preserves the caller environment through the subsequent reference probe or flag read. The invariant composes over arbitrary finite lists of denied Scripts.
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

inductive Form where
  | lexical | variable | function
  deriving DecidableEq, Lean.ToExpr

structure Trial where
  form : Form
  name : String
  expected : Failure
  deriving Lean.ToExpr

def Trial.code (earlierVar : Bool) (t : Trial) : Declarations :=
  let prev : List Name := if earlierVar then [⟨.binding,"x"⟩] else []
  match t.form with
  | .lexical => ⟨[key t.name],prev⟩
  | .variable => ⟨[],prev ++ [⟨.binding,t.name⟩]⟩
  | .function => ⟨[],prev ++ [⟨.ordinary,t.name⟩]⟩

def allRefused (e : Env) (earlierVar : Bool) (trials : List Trial) :=
  trials.all fun t => decide (preflight e (t.code earlierVar) = some t.expected)

theorem allRefused_iff {e xs trials} :
    allRefused e xs trials = true ↔ ∀ t ∈ trials, Refused e (t.code xs) t.expected := by
  rw [allRefused,Values.checked_all]
  exact ⟨fun ok t mem => refused_iff.mp (of_decide_eq_true (ok t mem)),
    fun ok t mem => decide_eq_true (refused_iff.mpr (ok t mem))⟩

def falseV := Objects.Value.primitive (.flag false)
def counter := key "executed"

def oldValue (strict : Bool) (e : Env) :=
  e.read (.script strict) counter = some falseV ∧
  ∀ call : Calls Unit, Get call ⟨[e.target],()⟩ 0 counter (.object 0) 1
    (.normal falseV,⟨[e.target],()⟩)

def unresolved (strict : Bool) (e : Env) :=
  find (key "x") e.locals = none ∧ ∀ tail : List Object,
  GlobalTop.missing strict "x" ⟨e.target :: tail,()⟩

theorem noX (strict : Bool) {e : Env} (localX : find (key "x") e.locals = none)
    (missing : e.target.own (key "x") = none) (bare : e.target.prototype = none) :
    unresolved strict e := by
  refine ⟨localX,fun tail => ?_⟩
  let h : Heap Unit := ⟨e.target::tail,()⟩
  let c := GlobalTop.context strict "x" GlobalTop.absent
  have result : search h 0 (key "x") h.nodes.length = some none :=
    (Search.missing (n := tail.length) (o := e.target) (h := h) (i := 0) rfl missing bare).run
  have absent : Compound.Env.has c h (.object 0 false) = some (.normal false,h) := by
    rw [Compound.Env.has]
    change (do
      let found ← search h 0 (key "x") h.nodes.length
      if !found.isSome then return (Objects.Completion.normal false,h)
      if false then return ← Compound.Env.visible c h 0
      return (Objects.Completion.normal true,h)) = _
    rw [result];rfl
  change Compound.Env.resolve c h _ = _ ∧ _
  constructor
  · rw [Compound.Env.resolve,absent];rfl
  · rfl

def After (strict earlier : Bool) (e : Env) :=
  if earlier then unresolved strict e else oldValue strict e

inductive Series (strict earlier : Bool) : Env → List Trial → Env → Prop where
  | nil : Series strict earlier e [] e
  | next : Refused e (t.code earlier) t.expected → After strict earlier e →
      Series strict earlier e rest u → Series strict earlier e (t::rest) u

theorem observations (h : allRefused e xs trials = true) (post : After strict xs e) :
    Series strict xs e trials e := by
  induction trials with
  | nil => exact .nil
  | cons t tail ih =>
    have all := allRefused_iff.mp h
    exact .next (all t (.head _)) post (ih (allRefused_iff.mpr
      (fun trial m => all trial (.tail _ m))))

theorem Series.exact (run : Series strict xs e trials f) :
    f = e ∧ ∀ t ∈ trials,
      (∀ body, execute e (t.code xs) body = some (some t.expected,e)) ∧
      Decision e (t.code xs) (some t.expected) ∧ After strict xs e := by
  induction run with
  | nil => exact ⟨rfl,fun _ mem => nomatch mem⟩
  | next denied post _ ih =>
    refine ⟨ih.1,?_⟩
    intro t mem
    cases mem with
    | head => exact ⟨denied.2,denied.1,post⟩
    | tail _ mem => exact ih.2 t mem

end JsProof.Test262.GlobalBridge
