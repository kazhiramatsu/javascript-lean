import Test262IteratorProposalArraysRun

set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.IteratorProposalArrays
open Objects
open IteratorTrace (Memory Cell data)
open IteratorMapped (Opened opened)
open IteratorProposal (Method)
open GeneratorMeta (V key guarded)
open IteratorPlan (static_get)
open Iteration.Proposal (Plan Started Visits validate start_iff beginAt visited)

def Observed (s : Store) (q : Query) (out : Store) :=
  ∃ a t b u item v skip p k r h z,
    Chosen s q.source a t ∧ Opened t.heap a none b u ∧
    IteratorMapped.Read u b.source (key "includes") (.object Method.includes.id) ∧
    eval {t with heap := u} q.item = some (item,v) ∧ q.skip.eval = some skip ∧
    validate (.includes item skip) = .accept p ∧
    Started (context b.source) v.heap (.includes item skip) (.object b.source) (.normal (k,r),h) ∧
    Visits (hooks b.source) r (beginAt p) h (.normal (result q.expected),z) ∧
    (data z).invalid = false ∧ out = {v with heap := z}

theorem observed {s q out} (ok : evaluate s q = some out) : Observed s q out := by
  unfold evaluate at ok
  obtain ⟨⟨a,t⟩,src,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨b,u⟩,array,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,linked,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨item,v⟩,ev,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨skip,skipped,ok⟩ := Assign.bind_some_iff.mp ok
  cases val : validate (.includes item skip) with
  | reject => rw [val] at ok; cases ok
  | accept p =>
    rw [val] at ok
    obtain ⟨⟨tag,h⟩,ready,ok⟩ := Assign.bind_some_iff.mp ok
    cases tag with
    | normal saved =>
      obtain ⟨k,r⟩ := saved
      obtain ⟨⟨ans,z⟩,stepped,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,observed,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,valid,eq⟩ := Assign.bind_some_iff.mp ok
      have same := compared (guarded observed)
      cases same
      exact ⟨a,t,b,u,item,v,skip,p,k,r,h,z,chosen src,opened array,
        static_get (of_decide_eq_true (guarded linked)),ev,skipped,val,start_iff.mp ready,
        visited stepped,of_decide_eq_true (guarded valid),(Option.some.inj eq).symm⟩
    | _ => cases ok

inductive Observations : Store → List Query → Store → Prop where
  | nil : Observations s [] s
  | cons : Observed s q t → Observations t qs z → Observations s (q::qs) z

theorem ran {s qs z} (ok : run s qs = some z) : Observations s qs z := by
  induction qs generalizing s with
  | nil => cases ok; exact .nil
  | cons _ _ ih =>
    obtain ⟨_,one,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (observed one) (ih rest)

def Verified (p : Program) := ∃ t z, declarations initial p.declarations = some t ∧
    Observations t p.queries z

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases done : execute p with
  | none => rw [done] at ok; cases ok
  | some t =>
    obtain ⟨_,setup,body⟩ := Assign.bind_some_iff.mp done
    exact ⟨_,_,setup,ran body⟩

end JsProof.Test262.IteratorProposalArrays
