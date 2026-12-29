import Test262IteratorProposalStepsRun

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalSteps
open Objects
open IteratorTrace (Memory Cell Response data helperProto nextFn)
open GeneratorMeta (V key guarded)
open Keyed.Constructor (nextKey)
open IteratorPlan (static_get)
open IteratorProposalValidation (request)
open Iteration.Proposal (Plan beginAt validate Visits Started visited start_iff)

def ObservedAtNext (a : Form) (i : ObjectId) (r : Iteration.Record) (p : Plan) (h : Memory)
    (out : Response) :=
  ∃ id t, makeHelper h = (id,t) ∧ h.node id = none ∧
    (∀ op : Calls Cell, Get op t id nextKey (.object id) t.nodes.length (.normal (.object nextFn),t)) ∧
    Iteration.Proposal.Group.Resumed (machine a i r) t (some (beginAt p)) .next (none,out)

theorem carried {a i r p h out} (ok : delayed a i r p h = some out) :
    ObservedAtNext a i r p h out := by
  unfold delayed at ok
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨saved,ans⟩,ran,eq⟩ := Assign.bind_some_iff.mp rest
  cases saved with
  | some => cases eq
  | none =>
    cases eq
    exact ⟨_,_,rfl,h.allocate_fresh {prototype := some helperProto},static_get (of_decide_eq_true (guarded read)),
      Iteration.Proposal.Group.resumed ran⟩

inductive Continued (pr : Program) (i : ObjectId) (p : Plan) :
    Iteration.Guard.Prepared Cell → Response → Prop where
  | typeError (immediate : pr.deferred = false) : Continued pr i p (.typeError,h) (.typeError,h)
  | throws (immediate : pr.deferred = false) :
      Continued pr i p (.throwValue e,h) (.throwValue e,h)
  | search (immediate : pr.deferred = false) (mode : p = .search x skip)
      (scan : Visits (hooks pr.form i) r (beginAt p) h z) (value : eager z = some out) :
      Continued pr i p (.normal (k,r),h) out
  | group (later : pr.deferred = true) (mode : IteratorProposalFirst.isLazy p = true)
      (next : ObservedAtNext pr.form i r p h out) :
      Continued pr i p (.normal (k,r),h) out

theorem continued {pr i p before out} (ok : continueAt pr i p before = some out) :
    Continued pr i p before out := by
  obtain ⟨tag,h⟩ := before
  cases tag with
  | typeError =>
    cases lazy : pr.deferred with
    | true => rw [continueAt,lazy] at ok; cases ok
    | false => rw [continueAt,lazy] at ok; cases ok; exact .typeError lazy
  | throwValue =>
    cases lazy : pr.deferred with
    | true => rw [continueAt,lazy] at ok; cases ok
    | false => rw [continueAt,lazy] at ok; cases ok; exact .throws lazy
  | normal pair =>
    obtain ⟨k,r⟩ := pair
    cases p with
    | search =>
      cases lazy : pr.deferred with
      | true => rw [continueAt,lazy] at ok; cases ok
      | false =>
        rw [continueAt,lazy] at ok
        obtain ⟨_,run,value⟩ := Assign.bind_some_iff.mp ok
        exact .search lazy rfl (visited run) value
    | chunks | windows =>
      cases lazy : pr.deferred with
      | false => rw [continueAt,lazy] at ok; cases ok
      | true => rw [continueAt,lazy] at ok; exact .group lazy rfl (carried ok)

def Performed (pr : Program) (out : Response) :=
  ∃ i h v p opened, Instance pr.form i h ∧
    (∀ op : Calls Cell, Get op h i (key pr.method.name) (.object i) h.nodes.length
      (.normal (.object pr.method.id),h)) ∧
    pr.arg.eval = some v ∧ validate (request pr.method v .undef) = .accept p ∧
    Started (context pr.form i) h (request pr.method v .undef) (.object i) opened ∧
    Continued pr i p opened out

theorem performed {pr out} (ok : execute pr = some out) : Performed pr out := by
  unfold execute at ok
  obtain ⟨⟨i,h⟩,made,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,found,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,ev,ok⟩ := Assign.bind_some_iff.mp ok
  cases val : validate (request pr.method v .undef) with
  | reject =>
    dsimp only at ok
    rw [val] at ok
    cases ok
  | accept p =>
    dsimp only at ok
    rw [val] at ok
    obtain ⟨opened,started,continuedAt⟩ := Assign.bind_some_iff.mp ok
    exact ⟨i,h,v,p,opened,instance_created made,static_get (of_decide_eq_true (guarded found)),
      ev,val,start_iff.mp started,continued continuedAt⟩

def Verified (pr : Program) :=
  ∃ out, Performed pr out ∧ (data out.2).invalid = false ∧ history out.2 = events pr.form.body ∧
    (history out.2).contains "close" = false ∧ accepts pr.claim out = true

theorem verified {pr : Program} (ok : check pr = true) : Verified pr := by
  unfold check at ok
  cases done : execute pr with
  | none => rw [done] at ok; cases ok
  | some out =>
    rw [done] at ok
    have hit : agrees pr out = true := ok
    obtain ⟨both,claim⟩ := Bool.and_eq_true_iff.mp hit
    have ⟨valid,trace⟩ := of_decide_eq_true both
    exact ⟨out,performed done,valid,trace,by rw [trace]; exact no_close _,claim⟩

end JsProof.Test262.IteratorProposalSteps
