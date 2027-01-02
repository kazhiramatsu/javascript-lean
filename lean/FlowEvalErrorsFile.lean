import FlowEvalErrorsException

/-!
Use a universal callback contract over incoming stores and following
plans. A single instance recovers the syntactic reason. Conversely,
that reason gives a trace for every supplied heap and continuation.
The same source scanner, token restoration and mode filter are used.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalErrorsComposition
open Objects DescriptorScripts
open EvalErrors (Rule Facts)
open Descriptors (Code Computation expansion)
open Flow (Runs)
variable {sys : Descriptors.Runtime} {h t u : Store} {strict helper : Bool}
  {p : EvalErrors.Program} {q : Rule} {qs : Facts}
  {proto : ObjectId} {result : Objects.Completion V} {src : String}


open EvalErrors (parseProgram)
def Caught (p : EvalErrors.Program) (strict : Bool) :=
  ∀ (h : Store) (proto : ObjectId) (after : V → Computation),
    Trace (callback p strict proto after) h (.throwValue (.object h.nodes.length))
      (h.allocate (error proto)).2

theorem reason_iff :
    Caught p strict ↔ ∃ why, EvalErrors.Inner.reason p strict = some why := by
  constructor
  · intro ok
    have one := ok fresh root (fun _ => .blocked "continuation must not run")
    rw [Trace,Flow.VM.execution_iff,interrupted,evaluate_iff] at one
    exact one.1
  · intro reason h proto after
    rw [Trace,Flow.VM.execution_iff,interrupted,evaluate_iff]
    exact ⟨reason,rfl,rfl⟩

theorem caught_iff : Caught p strict ↔ EvalErrors.Caught p strict := by
  constructor
  · intro ok h proto k
    let after : V → Computation := fun _ => .blocked "unreachable"
    have run := ok h proto after
    obtain ⟨_,node,_,_,rest⟩ := protected_prefix run
    exact ⟨_,error proto,(callback_iff after k).mp run,node,rfl,rest⟩
  · intro old h proto after
    let k : V → Store → Option (Outcome State V) := fun _ _ => none
    obtain ⟨t,_,ran,_⟩ := old h proto k
    have step := (callback_iff after k).mpr ran
    rw [Trace,Flow.VM.execution_iff,interrupted,evaluate_iff] at step
    cases step.2.2
    rw [Trace,Flow.VM.execution_iff,interrupted,evaluate_iff]
    exact step

def Observed (strict helper : Bool) (p : EvalErrors.Program) := helper = false ∧ Caught p strict

theorem observed_iff :
    Observed strict helper p ↔ EvalErrors.Completes strict helper p ∧ EvalErrors.Caught p strict := by
  constructor
  · rintro ⟨no,ran⟩
    obtain ⟨q,found⟩ := reason_iff.mp ran
    exact ⟨⟨no,q,EvalErrors.explained found⟩,caught_iff.mp ran⟩
  · exact fun h => ⟨h.1.1,caught_iff.mpr h.2⟩

def Pass (helper strict : Bool) (src : String) :=
  ∃ ts p, LexedWith SearchScripts.lexAll strict src ts ∧ parseProgram ts = some p ∧
    Observed strict helper p

theorem pass_iff : Pass helper strict src ↔ EvalErrors.Pass helper strict src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observed_iff

theorem pass {src header body : String} {ts : Lex.Tokens} {p : Option EvalErrors.Program}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : SearchScripts.lexAll body = .ok ts) (parsed : parseProgram ts = p)
    (evaluated : p.any (EvalErrors.check m helper) = true) (strict : Bool) (required : m.includes strict = true) :
    Pass helper strict (script strict src) := by
  cases p with
  | none => cases evaluated
  | some p =>
    obtain ⟨none,why⟩ := EvalErrors.checked_reason (p := p) evaluated strict required
    exact ⟨ts,p,lexedWith SearchScripts.lexAll bind comment tokenized strict,
      parsed,none,reason_iff.mpr why⟩

theorem replay (ok : Pass helper strict src) :
    ∃ ts p q, LexedWith SearchScripts.lexAll strict src ts ∧ parseProgram ts = some p ∧
      helper = false ∧ EvalErrors.Inner.reason p strict = some q ∧
      EvalErrors.Explains p strict q ∧ Caught p strict := by
  obtain ⟨ts,p,toks,parsed,flag,ran⟩ := ok
  obtain ⟨q,why⟩ := reason_iff.mp ran
  exact ⟨ts,p,q,toks,parsed,flag,why,EvalErrors.explained why,ran⟩

end JsProof.Test262.EvalErrorsComposition
