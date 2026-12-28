import Test262RegExpShieldRealm
import ObjectDelete

/-! Resolve the prototype before each deletion. The expression
succeeds in both Script modes. It removes the targeted descriptor
without calling an accessor or disturbing the other properties. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpShield
open Objects
open StringScripts (World)
open RegExpMatch (resolve Resolved resolved)

def erase (x : Target) (h : World) : Option World := do
  if resolve h x.path then
    let (.normal true,t) ← Deletion.remove h x.receiver x.property | none
    return t
  else none

structure Erased (x : Target) (h t : World) : Prop where
  owner : Resolved h x.path
  deleted : Deletion.Removed h x.receiver x.property (.normal true,t)
  mode : ∀ strict, (Deletion.remove h x.receiver x.property).map (Deletion.enforce strict) =
    some (.normal true,t)
  missing : ∃ o, t.node x.receiver = some o ∧ o.own x.property = none

theorem erased (ok : erase x h = some t) : Erased x h t := by
  unfold erase at ok
  split at ok
  next refs =>
    obtain ⟨_,removed,last⟩ := Assign.bind_some_iff.mp ok
    split at last
    next =>
      cases last
      have step := Deletion.remove_iff.mp removed
      obtain ⟨_,o,_,read,free,_⟩ := step.gone
      exact ⟨resolved refs,step,fun strict => by rw [removed];rfl,o,read,free⟩
    next => cases last
  next => cases ok

def deletes : List Target → World → Option World
  | [],h => some h
  | x :: xs,h => do deletes xs (← erase x h)

inductive Deleted : List Target → World → World → Prop where
  | nil : Deleted [] h h
  | cons : Erased x h u → Deleted xs u t → Deleted (x :: xs) h t

theorem deleted (ok : deletes xs h = some t) : Deleted xs h t := by
  induction xs generalizing h with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    rw [deletes] at ok
    obtain ⟨u,one,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (erased one) (ih rest)

theorem Deleted.still_missing {o : Object} (ok : Deleted xs h t) (start : h.node i = some o)
    (free : o.own k = none) : ∃ after, t.node i = some after ∧ after.own k = none := by
  induction ok generalizing o with
  | nil => exact ⟨_,start,free⟩
  | @cons x h u xs t step _ ih =>
    by_cases eq : i = x.receiver
    · subst i
      obtain ⟨_,after,before,done,gone,_,_,frame⟩ := step.deleted.gone
      rw [start] at before
      cases before
      apply ih done
      by_cases same : k = x.property
      · rw [same,gone]
      · rw [frame _ same,free]
    · have frame : u.node i = h.node i := (step.deleted.frame eq).1
      exact ih (frame.trans start) free

theorem Deleted.removed {x : Target} (ok : Deleted xs h t) (member : x ∈ xs) :
    ∃ o, t.node x.receiver = some o ∧ o.own x.property = none := by
  induction ok with
  | nil => cases member
  | cons step later ih =>
    cases member with
    | head =>
      obtain ⟨_,seen,gone⟩ := step.missing
      exact later.still_missing seen gone
    | tail _ m => exact ih m

end JsProof.Test262.RegExpShield
