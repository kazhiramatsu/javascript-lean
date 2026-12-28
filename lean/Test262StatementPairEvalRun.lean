import Test262StatementPairEvalProbe
import Test262StatementPairEvalVisibility

/-!
Var statements have empty completions. A successful original assertion returns the present value undefined, so even one such call overwrites an earlier strict directive. A trace records every actual assertion, including its optional message.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StatementPairEval
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Object ObjectId Descriptor)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open ArrowBindings (Store Closure)
open AnnexProperty (allowed permit)
open Objects.TopLevel (Env)
open StatementPair (Frame Place Ran)
open ArrowBindings (property)
open EvalResult (Site Engine perform)

structure Outcome where
  caller : Frame
  log : Log
  result : V

def finish (strict : Bool) (ps : List Probe) : Option V :=
  match ps with
  | [] => (Place.script strict).seed
  | _::_ => some .undef

def execute (strict : Bool) (p : Program) : Option Outcome := do
  let s ← reserve strict p.expected
  let (v,t) ← call strict p.code s
  let u ← commit t v p.expected
  let log ← confirm u p.probes
  pure ⟨u,log,StatementPair.observe (finish strict p.probes)⟩

structure Finished (strict : Bool) (p : Program) (out : Outcome) : Prop where
  result : out.result = StatementPair.observe (finish strict p.probes)
  trace : ∃ s v t, reserve strict p.expected = some s ∧ Called strict p.code s v t ∧
    commit t v p.expected = some out.caller ∧ Checked out.caller p.probes out.log

theorem execute_iff {strict p out} :
    execute strict p = some out ↔ Finished strict p out := by
  constructor
  · intro ok
    obtain ⟨s,reserved,r⟩ := unpack ok
    obtain ⟨⟨v,t⟩,called,r⟩ := unpack r
    obtain ⟨u,written,r⟩ := unpack r
    obtain ⟨vs,checked,r⟩ := unpack r
    cases r
    exact ⟨rfl,s,v,t,reserved,call_iff.mp called,written,confirm_iff.mp checked⟩
  · obtain ⟨u,vs,v⟩ := out
    rintro ⟨rfl,s,x,t,a,b,c,d⟩
    exact repack a (repack (call_iff.mpr b) (repack c (repack (confirm_iff.mpr d) rfl)))

theorem Finished.effects {strict p out} (ok : Finished strict p out) :
    out.log.length = p.probes.length ∧ out.caller.env.locals = [] ∧
    ∃ ts code s slot inner, AnnexConflict.Recovered p.code ts ∧
      StatementPair.parse ts = some code ∧ reserve strict p.expected = some s ∧
      Ran (.direct strict) code s slot inner ∧
      out.caller.heap = inner.heap ∧ out.caller.closure = inner.closure ∧
      out.caller.env.target.own (key "result") =
        some (.data (StatementPair.observe slot) true true false) ∧
      out.caller.env.target.own (key "fn") = visible strict code.first s ∧
      ∀ enabled, perform engine enabled (site strict) (.primitive (.text p.code)) s =
        some (.normal (StatementPair.observe slot),inner) ↔ enabled = true := by
  obtain ⟨_,s,v,t,a,b,c,d⟩ := ok
  obtain ⟨ts,code,slot,h,k,body,rfl⟩ := b.exposes
  obtain ⟨restored,heap,closure,result,binding,_⟩ := committed c
  exact ⟨d.count,restored,ts,code,s,slot,t,h,k,a,body,heap,closure,result,
    binding.trans (visibility body),b.perform_iff⟩

abbrev Action := StatementPair.Action

def asserted (p : Probe) : Action := fun s => do
  let _ ← p.compare s
  pure (.normal (some .undef),s)

def assertions : List Probe → Action
  | [] => TryFlow.empty
  | p :: ps => BlockAbrupt.follow (asserted p) (assertions ps)

theorem Checked.assertions {s ps vs} (ok : Checked s ps vs) :
    StatementPairEval.assertions ps s = some (.normal (if ps.isEmpty then none else some .undef),s) := by
  induction ok with
  | endOfList => rfl
  | @next _ ps _ p a b _ ih =>
    rw [StatementPairEval.assertions]
    have done := compared.mpr ⟨a,b⟩
    have one : asserted p s = some (.normal (some .undef),s) := repack done rfl
    cases ps <;> exact StatementPair.appended one ih

def initializing (strict : Bool) (p : Program) : Action := fun s => do
  let (v,t) ← call strict p.code s
  pure (.normal none,← commit t v p.expected)

def scriptBody (strict : Bool) (p : Program) :=
  BlockAbrupt.follow (BlockAbrupt.follow (StatementPair.initialValue (.script strict))
    (initializing strict p)) (assertions p.probes)

theorem Finished.outer {strict p out} (ok : Finished strict p out) :
    ∃ s, reserve strict p.expected = some s ∧ scriptBody strict p s =
      some (.normal (finish strict p.probes),out.caller) := by
  obtain ⟨_,s,v,t,a,b,c,d⟩ := ok
  have init : initializing strict p s = some (.normal none,out.caller) :=
    repack (call_iff.mpr b) (repack c rfl)
  have prior := StatementPair.appended (a := StatementPair.initialValue (.script strict))
    (s := s) (x := (Place.script strict).seed) rfl init
  have body := StatementPair.appended prior d.assertions
  refine ⟨s,a,?_⟩
  unfold scriptBody
  rw [body]
  cases p.probes <;> rfl

end JsProof.Test262.StatementPairEval
