import Test262ObjectCreateTailOrder
import Test262ObjectCreateTailRead

/-!
Both execution modes bind the complete Script. The harness flag is
explicit. A successful verifyProperty covers the measured enumerable
flag and actual deletion, with no restoration requested.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreateTail
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectCreate (World State address evaluate assign hooks postInc record quietChain)

variable {helper : Bool} {h t : World} {cs : List Command}

theorem Step.verified {obj : String} {field : Text} {e c : Bool}
    (ok : Step helper h (.verify obj field e c) t) :
    helper = true ∧ ∃ i o d after, address h (.slot obj) = some i ∧ h.node i = some o ∧
      o.own (.string field) = some d ∧ d.enumerable = e ∧
      (e = true ↔ Test262.Properties.Enumerates h i (.string field)) ∧
      d.configurable = c ∧ Test262.Properties.delete h i (.string field) = some (.normal c,t) ∧
      t.node i = some after ∧ (after.own (.string field)).isNone = c := by
  obtain ⟨enabled,ran⟩ := ok
  rw [verify] at ran
  obtain ⟨i,addr,ran⟩ := unpack ran
  obtain ⟨_,_,ran⟩ := unpack ran
  obtain ⟨o,node,ran⟩ := unpack ran
  obtain ⟨d,own,ran⟩ := unpack ran
  obtain ⟨_,enumerable,ran⟩ := unpack ran
  obtain ⟨_,silent,ran⟩ := unpack ran
  obtain ⟨_,visible,ran⟩ := unpack ran
  obtain ⟨_,configurable,ran⟩ := unpack ran
  obtain ⟨⟨completion,u⟩,deleted,ran⟩ := unpack ran
  cases completion with
  | normal had =>
    obtain ⟨_,accepted,ran⟩ := unpack ran
    obtain ⟨after,endNode,ran⟩ := unpack ran
    obtain ⟨_,gone,done⟩ := unpack ran
    cases done
    have chosen : ObjectCreate.watched o (.string field) o.ownKeys = e :=
      of_decide_eq_true (guarded visible)
    rw [ObjectCreate.own_keys_visible] at chosen
    have seen := ObjectCreate.visible_iff (s := field) node (guarded silent)
    rw [chosen] at seen
    have eq : had = c := of_decide_eq_true (guarded accepted)
    rw [eq] at deleted
    exact ⟨enabled,i,o,d,after,addr,node,own,of_decide_eq_true (guarded enumerable),seen,
      of_decide_eq_true (guarded configurable),deleted,endNode,of_decide_eq_true (guarded gone)⟩
  | _ => cases ran

theorem Ran.focus {front back : List Command} {c : Command}
    (ran : Ran helper h (front ++ c::back) t) :
    ∃ before after, Ran helper h front before ∧ Step helper before c after ∧
      Ran helper after back t := by
  induction front generalizing h with
  | nil =>
    cases ran with
    | next step more => exact ⟨_,_,.done,step,more⟩
  | cons x xs ih =>
    rw [List.cons_append] at ran
    cases ran with
    | next step more =>
      obtain ⟨before,after,pre,atStep,post⟩ := ih more
      exact ⟨before,after,.next step pre,atStep,post⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success helper

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check helper = true) (strict : Bool) :
    Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp checked⟩

theorem Pass.calls {strict src} (accepted : Pass helper strict src) :
    ∃ ts p start last, LexedWith lexAll strict src ts ∧ parse ts = some p ∧
      ObjectCreate.Prepared ObjectCreate.initial p.declarations start ∧
      Ran helper start p.commands last ∧
      ∀ front c back, p.commands = front ++ c::back →
        ∃ before after, Ran helper start front before ∧ Step helper before c after ∧
          Ran helper after back last := by
  obtain ⟨ts,p,lex,read,_,start,last,init,ran⟩ := accepted
  refine ⟨ts,p,start,last,lex,read,init,ran,?_⟩
  intro front c back split
  rw [split] at ran
  exact ran.focus
end JsProof.Test262.ObjectCreateTail
