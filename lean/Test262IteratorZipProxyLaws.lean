import Test262IteratorZipProxyRun

/-!
Each option trial receives the previous heap and a newly cleared
transcript. All negative primitive cases must fail in the acquisition
rules before any proxy transcript is accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipProxy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open IteratorZipRows (iteratorMethod)
open Objects.Proxies (Link Report)

inductive AllTrials (id : ObjectId) : List Trial → Memory → Prop where
  | empty : AllTrials id [] h
  | next (site : optionSite q h = (opts,s))
      (ran : Opened true false id (.object opts) s t)
      (log : t.extra.log.reverse = q.expected) (tail : AllTrials id qs t) :
      AllTrials id (q::qs) h

theorem all_trials {id qs h} (ok : trials id qs h = true) : AllTrials id qs h := by
  induction qs generalizing h with
  | nil => exact .empty
  | cons q qs ih =>
    rw [trials] at ok
    cases site : optionSite q h with
    | mk opts t =>
      rw [site] at ok
      dsimp only at ok
      split at ok
      · contradiction
      next u ran =>
        rw [Bool.and_eq_true] at ok
        exact .next site (opened ran) (of_decide_eq_true ok.1) (ih ok.2)

def Preliminary (keyed : Bool) (bad : List V) (labels : Labels) (advance : Text)
    (src : ObjectId) (h : Memory) : Prop :=
  ∃ a b w p id s t u,
    originals initial = (a,b,w) ∧
    (if keyed then p = w else
      let (noProto,start) := w.allocate {}
      Opened false true noProto .undef start p) ∧
    literal p keyed ["a","b"] [.object a,.object b] = some (id,s) ∧
    Opened keyed false id .undef s t ∧ Rejected keyed bad t u ∧
    group keyed a b labels advance u = some (src,h)

theorem prelim {keyed bad labels advance src h}
    (ok : parameters keyed bad labels advance = some (src,h)) :
    Preliminary keyed bad labels advance src h := by
  rw [parameters] at ok
  cases start : originals initial with
  | mk a pair =>
    cases pair with
    | mk b w =>
      rw [start] at ok
      obtain ⟨p,empty,ok⟩ := unpack ok
      obtain ⟨⟨i,s⟩,lit,ok⟩ := unpack ok
      obtain ⟨t,ready,ok⟩ := unpack ok
      obtain ⟨u,refused,ok⟩ := unpack ok
      refine ⟨a,b,w,p,i,s,t,u,start,?_,lit,opened ready,reject_each refused,ok⟩
      cases keyed with
      | true => cases empty; rfl
      | false => exact opened empty

def Passed : Program → Prop
  | .inputs keyed bad labels advance expected =>
    ∃ src h t, Preliminary keyed bad labels advance src h ∧
      Opened keyed false src .undef h t ∧ t.extra.log.reverse = expected
  | .options msg qs =>
    let (i,s) := emptyProxy msg
    AllTrials i qs s

theorem verified {p} (ok : verify p = true) : Passed p := by
  cases p with
  | options msg qs => exact all_trials ok
  | inputs keyed bad labels advance expected =>
    rw [verify] at ok
    split at ok
    · contradiction
    next _ _ prepared =>
      split at ok
      · contradiction
      next _ ran =>
        exact ⟨_,_,_,prelim prepared,opened ran,of_decide_eq_true ok⟩

end JsProof.Test262.IteratorZipProxy
