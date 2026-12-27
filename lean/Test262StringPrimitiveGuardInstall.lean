import ObjectStringMember
import ObjectDelete
import Test262StringForm

/-! Install a fresh data method by ordinary assignment. Reads expose
the replacement's identity. Deleting it succeeds in either mode, and
does not restore the former own descriptor. A later assignment on
the same prototype can therefore create a new enumerable property. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringPrimitiveGuard
open Objects
open Objects.Strings
open StringScripts (World getter)
open Conversion (toStringKey)

def installed (t : World) (p fn : ObjectId) : Bool :=
  match t.node p with
  | some o => match o.own toStringKey with
    | some (.data (.object i) true _ true) => decide (i = fn)
    | _ => false
  | none => false

def Installed (h : World) (p fn : ObjectId) (t : World) :=
  ∃ u o en, h.allocate {} = (fn,u) ∧ h.node fn = none ∧
    Member.Wrote getter u p toStringKey (.object fn) .assignment t ∧
    t.node p = some o ∧ o.own toStringKey = some (.data (.object fn) true en true) ∧
    Get getter t p toStringKey (.object p) 3 (.normal (.object fn),t)

theorem seen {t : World} (ok : installed t p fn = true) :
    ∃ o en, t.node p = some o ∧
      o.own toStringKey = some (.data (.object fn) true en true) := by
  rw [installed] at ok
  split at ok
  next o found =>
    split at ok
    next i en hit =>
      have same : i = fn := of_decide_eq_true ok
      subst i
      exact ⟨_,_,found,hit⟩
    next => cases ok
  next => cases ok

def install (h : World) (p : ObjectId) : Option (ObjectId × World) := do
  let (fn,u) := h.allocate {}
  let t ← Member.write getter u p toStringKey (.object fn) .assignment
  if installed t p fn then return (fn,t) else none

theorem installation (ok : install h p = some (fn,t)) : Installed h p fn t := by
  obtain ⟨u,put,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next yes =>
    cases rest
    obtain ⟨o,en,node,own⟩ := seen yes
    refine ⟨_,o,en,rfl,h.allocate_fresh {},Member.write_iff.mp put,node,own,?_⟩
    exact ⟨some ⟨p,.data _ true en true⟩,.own node own,.data⟩
  next => cases rest

def erase (h : World) (p : ObjectId) : Option World := do
  let (.normal true,t) ← Deletion.remove h p toStringKey | none
  return t

def Erased (h : World) (p : ObjectId) (t : World) :=
  Deletion.Removed h p toStringKey (.normal true,t) ∧
    (∀ strict, Deletion.enforce strict (.normal true,t) = (.normal true,t)) ∧
    (∃ before after, h.node p = some before ∧ t.node p = some after ∧
      after.own toStringKey = none ∧ after.prototype = before.prototype ∧
      ∀ k, k ≠ toStringKey → after.own k = before.own k) ∧
    ∀ q, q ≠ p → t.node q = h.node q ∧ t.extra = h.extra

theorem erased (ok : erase h p = some t) : Erased h p t := by
  obtain ⟨out,hit,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next =>
    cases rest
    have remove := Deletion.remove_iff.mp hit
    obtain ⟨a,b,ha,hb,gone,proto,_,others⟩ := remove.gone
    exact ⟨remove,fun _ => rfl,⟨a,b,ha,hb,gone,proto,others⟩,fun _ ne => remove.frame ne⟩
  next => cases rest

end JsProof.Test262.StringPrimitiveGuard
