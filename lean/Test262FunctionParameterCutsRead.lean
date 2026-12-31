import Test262FunctionParameterCutsTokens
import Test262FunctionAnonymousBinding
import Test262ScopeEvalInstantiation

/-! Require successful independent analysis of each original pair. TypeError is available as a false expectation in controls. -/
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

structure Program where
  cases : List Pair
  syntaxError : Bool
  deriving Lean.ToExpr

def admitted (p : Pair) := (separateFailure p).isSome && (complete p).isSome

def pairs : Nat → Tokens → Option (List Pair × Tokens)
  | 0,_ => none
  | n+1,t => do
    let ⟨.str a,_⟩::⟨.comma,_⟩::⟨.str b,_⟩::⟨.rb,_⟩::t ← take [.lb] t | none
    let p := Pair.mk a b
    guard (admitted p)
    match t with
    | ⟨.rb,_⟩::t => return ([p],t)
    | ⟨.comma,_⟩::⟨.rb,_⟩::t => return ([p],t)
    | ⟨.comma,_⟩::t =>
      let (ps,t) ← pairs n t
      return (p::ps,t)
    | _ => none

def parse (ts : Tokens) : Option Program := do
  let t ← dump ts
  let (ps,t) ← pairs 6 (← take [.word "const",.word "tests",.eq,.lb] t)
  return ⟨ps,← loop t⟩

def interval : ScopeEval.Interval := [[],["code"],["args","arguments"]]

def placement (strict : Bool) : ScopeEval.Place :=
  if strict then .isolated else .caller

theorem declares (strict : Bool) :
    ScopeEval.Instantiated strict interval "anonymous" (placement strict) := by
  cases strict
  · exact ScopeEval.instantiated false interval "anonymous"
  · exact ScopeEval.instantiated true interval "anonymous"

def formalLength : Parameter → Nat
  | .empty | .closure _ | .template .. => 0

def Introduces (d : Decl) : Prop :=
  ∀ strict h, ScopeEval.Instantiated strict interval "anonymous" (placement strict) ∧
    let (i,t) := FunctionNew.ordinary h "anonymous" (formalLength d.param)
    FunctionAnonymousBinding.Fresh h "anonymous" i t

theorem introduces (d : Decl) : Introduces d := by
  intro strict h
  refine ⟨declares _,?_⟩
  cases d with
  | mk x _ =>
    cases x <;> exact FunctionAnonymousBinding.fresh _ _

inductive Inspected (p : Pair) : Fault → Prop where
  | syntaxError :
    Finished p.param p.body →
    assemble p = dumped p →
    FunctionEarlyEval.Inside (assemble p) ts →
    declaration ts = some d → Introduces d →
    Finished p.param p.body →
    (∀ t, Prepared argument toText t (builder p).args (.ok ⟨p.param,p.body⟩,t)) →
    simple p.param = true → simple p.body = true →
    Conflict p f →
    Inspected p f

theorem inspected {p} (ok : admitted p = true) : ∃ f, Inspected p f := by
  have ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  cases failed : separateFailure p with
  | none => rw [failed] at a; cases a
  | some issue =>
    cases whole : complete p with
    | none => rw [whole] at b; cases b
    | some d =>
      obtain ⟨ts,scan,decl⟩ := Assign.bind_some_iff.mp whole
      obtain ⟨s,t,problem⟩ := reason failed
      rw [← assembled] at scan
      exact ⟨issue,.syntaxError (finished ..) (assembled p)
        (FunctionEarlyEval.inside scan) decl (introduces d) (finished ..) (prepared p) s t problem⟩

end JsProof.Test262.FunctionParameterCuts
