import Test262IteratorProposalCountsRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalCounts
open Objects
open GeneratorMeta (key guarded)
open IteratorProposal (Method)
open IteratorTrace (Memory data)
open IteratorMapped (Read)
open IteratorPlan (static_get)
open IteratorProposalDirect (Invoked invoked)

inductive Single (b : Body) (h : Memory) : Command → Memory → Prop where
  | reset : read h = some c → Single b h .reset (write h {c with index := .ofNat 0})
  | inspect : read h = some c → observes c obs = true → Single b h (.inspect obs) h
  | query {q : Query} {t : Memory} :
      Read h receiver (key "includes") (.object Method.includes.id) →
      Invoked (hooks b) h (.object receiver) false q.args (status,t) →
      (data t).invalid = false → accepts q.expected (status,t) = true →
      Single b h (.query q) t

theorem stepped {b h c t} (ok : single b h c = some t) : Single b h c t := by
  cases c <;> rw [single] at ok
  case reset =>
    obtain ⟨_,state,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact .reset state
  case inspect =>
    obtain ⟨_,state,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,claim,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact .inspect state (guarded claim)
  case query =>
    obtain ⟨_,read,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,ran,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,valid,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,test,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact .query (static_get (of_decide_eq_true (guarded read))) (invoked ran)
      (of_decide_eq_true (guarded valid)) (guarded test)

inductive Runs (b : Body) : Memory → List Command → Memory → Prop where
  | nil : Runs b h [] h
  | cons : Single b h c t → Runs b t cs u → Runs b h (c::cs) u

theorem ran {b h cs u} (ok : run b h cs = some u) : Runs b h cs u := by
  induction cs generalizing h with
  | nil => cases ok; exact .nil
  | cons _ _ ih =>
    obtain ⟨_,one,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped one) (ih rest)

def Verified (p : Program) :=
  (home p.body).node receiver = some (source p.body) ∧
  ∃ t, Runs p.body (home p.body) p.commands t

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p.body (home p.body) p.commands with
  | none => rw [hit] at ok; cases ok
  | some t => exact ⟨literal _,_,ran hit⟩

end JsProof.Test262.IteratorProposalCounts
