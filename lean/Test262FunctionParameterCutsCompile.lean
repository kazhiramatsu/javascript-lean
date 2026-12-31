import Test262FunctionParameterCutsReason

/-! The final function source assembled by the constructor need not be parsed on these abrupt branches. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionParameterCuts
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionBodyConversion (literal parameter all_arguments parameters)
open Iteration

open FunctionEarlyEval (inside Inside nested)

def lexical (s : Text) : Option Fault := do
  if let 47::42::_ := s then
    guard (JsProof.Test262.Runtime.Lex.read false false '/' ((s.drop 1).map Char.ofNat)).isNone
    return .comment
  let stem ← lastTick s
  let [⟨.word x,_⟩,⟨.eq,_⟩] ← FunctionEarlyEval.nested stem | none
  guard (identifier x)
  return .template

def separateFailure (p : Pair) : Option Fault := do
  guard (simple p.param && simple p.body)
  match FunctionEarlyEval.nested p.param with
  | none => lexical p.param
  | some (⟨.rp,_⟩::_) => return .close
  | some [⟨.word x,_⟩,⟨.eq,_⟩,⟨.word "function",_⟩,⟨.lp,_⟩] =>
    guard (identifier x)
    return .expression
  | some [] =>
    let ⟨.rp,_⟩::_ ← FunctionEarlyEval.nested (bodyText p) | none
    return .body
  | _ => none

theorem lex_failure {p : Pair} {issue} (failed : nested p.param = none)
    (ok : lexical p.param = some issue) : Conflict p issue := by
  unfold lexical at ok
  split at ok
  · rename_i _ eq
    obtain ⟨absent,rfl⟩ := allowed ok
    exact .block eq failed absent
  · obtain ⟨s,tick,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨ts,scan,out⟩ := Assign.bind_some_iff.mp rest
    split at out
    · obtain ⟨id,rfl⟩ := allowed out
      exact .tick failed tick (inside scan) id
    · cases out

theorem guard_ok {b : Bool} {u : Unit}
    (h : (guard (f := Option) (b = true)) = some u) : b = true := by
  cases b <;> cases h
  rfl

theorem reason {p issue} (ok : separateFailure p = some issue) :
    simple p.param = true ∧ simple p.body = true ∧ Conflict p issue := by
  obtain ⟨u,good,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (guard_ok good)
  refine ⟨a,b,?_⟩
  split at ok
  · exact lex_failure (by assumption) ok
  · cases ok
    exact .close (inside (by assumption))
  · obtain ⟨id,rfl⟩ := allowed ok
    exact .expression (inside (by assumption)) id
  · obtain ⟨ts,scan,out⟩ := Assign.bind_some_iff.mp ok
    split at out
    · cases out
      exact .body (inside (by assumption)) (inside scan)
    · cases out
  · cases ok

end JsProof.Test262.FunctionParameterCuts
