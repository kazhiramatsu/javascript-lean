import Test262IteratorProposalValidationRealm

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalValidation
open Objects
open GeneratorMeta (key V guarded)
open IteratorProposal (Method)
open IteratorPlan (staticRead static_get)
open Iteration.Proposal (Request Fault start Started start_iff validate)
open Iteration.Guard (Prepared)

structure Trial where
  reset : Bool
  method : Method
  first : Argument
  second : Argument
  expected : Fault
  observed : Values.Datum
  deriving Repr, Lean.ToExpr

structure Program where
  kind : Hook
  trials : List Trial
  deriving Repr, Lean.ToExpr

def before (c : Trial) (h : Memory) : Memory :=
  if c.reset then {h with extra := {h.extra with closed := false}} else h

def exception (e : Fault) : Prepared Cell → Bool
  | (.typeError,_) => decide (e = .typeError)
  | (.throwValue (.object i),h) =>
    decide (e = .rangeError ∧ staticRead h i (key "constructor") = some (.object rangeId))
  | _ => false

inductive Exception : Fault → Prepared Cell → Prop where
  | typeError : Exception .typeError (.typeError,h)
  | rangeError :
      (∀ ops : Calls Cell, Get ops h i (key "constructor") (.object i) h.nodes.length
        (.normal (.object rangeId),h)) → Exception .rangeError (.throwValue (.object i),h)

theorem recognized {e result} (ok : exception e result = true) : Exception e result := by
  obtain ⟨tag,h⟩ := result
  cases tag with
  | typeError =>
    have yes : e = .typeError := of_decide_eq_true ok
    cases yes
    exact .typeError
  | throwValue err =>
    cases err with
    | object i =>
      have eq : e = .rangeError ∧ staticRead h i (key "constructor") = some (.object rangeId) :=
        of_decide_eq_true ok
      rw [eq.1]
      exact .rangeError (static_get eq.2)
    | _ => cases ok
  | normal => cases ok

def field (h : Memory) : Hook → Values.Datum
  | .method => .flag h.extra.closed
  | .getter => .number (.ofNat h.extra.gets)

def trial (kind : Hook) (h : Memory) (c : Trial) : Option Memory := do
  guard (decide (staticRead h owner (key c.method.name) = some (.object c.method.id)))
  let a ← c.first.eval
  let b ← c.second.eval
  guard (decide (validate (request c.method a b) = .reject c.expected))
  let out ← start (context kind) h (request c.method a b) (.object owner)
  guard (exception c.expected out)
  guard (decide (out.2.extra.invalid = false ∧ out.2.extra.next = 0 ∧ field out.2 kind = c.observed))
  return out.2

def Tested (kind : Hook) (h : Memory) (c : Trial) (t : Memory) :=
  (∀ ops : Calls Cell, Get ops h owner (key c.method.name) (.object owner) h.nodes.length
    (.normal (.object c.method.id),h)) ∧
  ∃ a b res, c.first.eval = some a ∧ c.second.eval = some b ∧
    validate (request c.method a b) = .reject c.expected ∧
    Started (context kind) h (request c.method a b) (.object owner) (res,t) ∧
    Exception c.expected (res,t) ∧
    t.extra.invalid = false ∧ t.extra.next = 0 ∧ field t kind = c.observed

theorem tested {kind h c t} (ok : trial kind h c = some t) : Tested kind h c t := by
  unfold trial at ok
  obtain ⟨_,read,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨a,left,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,right,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,validation,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨res,u⟩,started,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,caught,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,obs,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨static_get (of_decide_eq_true (guarded read)),a,b,res,left,right,
    of_decide_eq_true (guarded validation),start_iff.mp started,
    recognized (guarded caught),of_decide_eq_true (guarded obs)⟩

def run (kind : Hook) : Memory → List Trial → Option Memory
  | h,[] => some h
  | h,c::cs => (trial kind (before c h) c).bind fun t => run kind t cs

inductive Tests (kind : Hook) : Memory → List Trial → Memory → Prop where
  | nil : Tests kind h [] h
  | cons : Tested kind (before c h) c u → Tests kind u cs z → Tests kind h (c::cs) z

theorem ran {kind h cs z} (done : run kind h cs = some z) : Tests kind h cs z := by
  induction cs generalizing h with
  | nil => cases done; exact .nil
  | cons c cs ih =>
    obtain ⟨_,one,rest⟩ := Assign.bind_some_iff.mp done
    exact .cons (tested one) (ih rest)

def check (p : Program) := (run p.kind (initial p.kind) p.trials).isSome

def Verified (p : Program) := ∃ h, Tests p.kind (initial p.kind) p.trials h

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases done : run p.kind (initial p.kind) p.trials with
  | none => rw [done] at ok; cases ok
  | some h => exact ⟨h,ran done⟩

end JsProof.Test262.IteratorProposalValidation
