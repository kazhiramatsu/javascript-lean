import Test262SmTargetLexicalRounds

/-!
For every accepted lexical-target probe, dynamic code and early errors are checked before the loops. The induction builds the exact number of calls and constructions. For the nested eval Script the last completion is the final receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetLexical
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)
open SmTargetCall (target same counter loopHead world proto current expected Rounds)
open CallTarget (Frame getNewTarget)

open SmTargetCall (Active step function cell)


def approved (p : Program) :=
  (decide (0 < p.count) && decide (p.count ≤ 2^53)) && (p.plan.allowed && accepted p.checks)

def Runs (p : Program) :=
  (0 < p.count ∧ p.count ≤ 2^53) ∧ (Prepared p.plan ∧ Body p.checks) ∧
  ∀ strict, ∃ t, Trace strict p (SmTargetCall.base p.name 1) t

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true_iff,Bool.and_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_iff,
    decide_eq_true_iff,prepared_iff,accepted_iff]
  exact ⟨fun yes => ⟨yes.1,yes.2,fun strict =>
    complete yes.2.2 yes.1.2 strict (SmTargetCall.active ..)⟩,fun ok => ⟨ok.1,ok.2.1⟩⟩

theorem Runs.evalEnd {p : Program} (ok : Runs p) (plan : p.plan = .evaluate a b c) (strict : Bool) :
    ∃ u t : Store, u.node u.nodes.length = none ∧ t.node u.nodes.length = some cell ∧
      SmTargetCall.result true u = .object u.nodes.length ∧
      Trace strict p (SmTargetCall.base p.name 1) t := by
  obtain ⟨t,trace⟩ := ok.2.2 strict
  have original := trace
  obtain ⟨mid,_,final⟩ := trace
  rw [plan] at final
  change Rounds p.count (Visit strict true p) 0 p.count mid t at final
  obtain ⟨_,u,_,last⟩ := final.last ok.1.1
  have done := last.finish
  rw [plan,exit] at done
  obtain ⟨fresh,actual,result⟩ := done.allocated
  exact ⟨u,t,fresh,actual,result,original⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTargetLexical
