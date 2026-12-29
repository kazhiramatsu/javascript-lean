import Test262IteratorProposalGroups
import ObjectLineage

/-! One direct or borrowed call on a fresh generator. The eager branch
runs the search through the first match or exhaustion. The lazy branch
allocates a helper without performing a first source request. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalFinite
open Objects
open IteratorProposalSequence (Memory data context hooks install value)
open IteratorProposalCall (bound Bound linked beginCall)
open IteratorProposalValidation (request)
open IteratorProposal (Method)
open IteratorProposalFirst (isLazy)
open IteratorPlan (iterCtor iterProto staticRead static_get)
open IteratorSurface (globalId)
open Iteration.Proposal (Plan scan Visits beginAt start start_iff Started)
open GeneratorMeta (key V guarded)
open Values (Text)

def deliver (h : Memory) (i : ObjectId) (r : Iteration.Record) (p : Plan) : Option (V × Memory) :=
  if isLazy p then
    let (f,t) := install i p h r
    some (.object f.helper,t)
  else do
    let (notice,t) ← scan (hooks i) r 24 (beginAt p) h
    match notice with
    | .normal .endOfInput => some (.primitive (.flag false),t)
    | .normal .found => some (.primitive (.flag true),t)
    | _ => none

inductive Delivered (h : Memory) (i : ObjectId) (r : Iteration.Record) (p : Plan) : V → Memory → Prop where
  | later (lazy : isLazy p = true) :
      Delivered h i r p (.object (install i p h r).1.helper) (install i p h r).2
  | missed (now : isLazy p = false)
      (ran : Visits (hooks i) r (beginAt p) h (.normal .endOfInput,t)) :
      Delivered h i r p (.primitive (.flag false)) t
  | hit (now : isLazy p = false)
      (ran : Visits (hooks i) r (beginAt p) h (.normal .found,t)) :
      Delivered h i r p (.primitive (.flag true)) t

theorem delivered {h i r p v t} (ok : deliver h i r p = some (v,t)) :
    Delivered h i r p v t := by
  unfold deliver at ok
  cases lazy : isLazy p with
  | true =>
    rw [lazy] at ok
    cases ok
    exact .later lazy
  | false =>
    rw [lazy] at ok
    dsimp only at ok
    obtain ⟨⟨notice,g⟩,ran,ok⟩ := Assign.bind_some_iff.mp ok
    cases notice with
    | normal a =>
      cases a with
      | found => cases ok; exact .hit lazy (Iteration.Proposal.visited ran)
      | endOfInput => cases ok; exact .missed lazy (Iteration.Proposal.visited ran)
      | yieldArray => cases ok
    | _ => cases ok

inductive Expectation where
  | normal
  | typeOf (expected : Text)
  | boolean (expected : Bool)
  | instanceOf
  deriving Repr, Lean.ToExpr

def booleanTag : Text := [98,111,111,108,101,97,110]

def accepts (h : Memory) : V → Expectation → Bool
  | _,.normal => true
  | .primitive (.flag _),.typeOf tag => decide (tag = booleanTag)
  | .primitive (.flag b),.boolean c => decide (b = c)
  | .object i,.instanceOf =>
    decide (staticRead h globalId (key "Iterator") = some (.object iterCtor) ∧
      staticRead h iterCtor (key "prototype") = some (.object iterProto) ∧
      Lineage.contains h i iterProto = some true)
  | _,_ => false

def Accepts (h : Memory) : V → Expectation → Prop
  | _,.normal => True
  | .primitive (.flag _),.typeOf tag => tag = booleanTag
  | .primitive (.flag b),.boolean c => b = c
  | .object i,.instanceOf =>
    IteratorProposalSequence.Read h globalId (key "Iterator") (.object iterCtor) ∧
    IteratorProposalSequence.Read h iterCtor (key "prototype") (.object iterProto) ∧
    Reach h i iterProto
  | _,_ => False

theorem accepted {h v e} (ok : accepts h v e = true) : Accepts h v e := by
  cases e with
  | normal => cases v <;> exact True.intro
  | typeOf =>
    cases v with
    | primitive d => cases d <;> first | cases ok | (rw [Accepts]; exact of_decide_eq_true ok)
    | _ => cases ok
  | boolean =>
    cases v with
    | primitive d => cases d <;> first | cases ok | (rw [Accepts]; exact of_decide_eq_true ok)
    | _ => cases ok
  | instanceOf =>
    cases v with
    | object i =>
      obtain ⟨one,two,three⟩ := of_decide_eq_true ok
      exact ⟨static_get one,static_get two,(Lineage.contains_iff three).mp rfl⟩
    | _ => cases ok

def openMethod (h : Memory) (i : ObjectId) (m : Method) (x : V) (borrow : Bool) :=
  if borrow then beginCall (context i) h m [.object i,x]
  else start (context i) h (request m x .undef) (.object i)

theorem opened {h i m x borrow out} (ok : openMethod h i m x borrow = some out) :
    Started (context i) h (request m x .undef) (.object i) out := by
  cases borrow with
  | false => exact start_iff.mp ok
  | true =>
    change beginCall (context i) h m [.object i,x] = some out at ok
    unfold beginCall at ok
    obtain ⟨_,_,started⟩ := Assign.bind_some_iff.mp ok
    exact start_iff.mp started

end JsProof.Test262.IteratorProposalFinite
