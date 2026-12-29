import Test262StringRawGetterObserve
import ObjectDelete

/-! An explicit delete is followed by a fresh property reference.
Both operations must return true. Reusing the earlier base after a
possible mutation or silently ignoring a rejected write is excluded. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringRawGetter
open Objects
open StringScripts (World getter)
open Values (Text)

def replace (h : World) (name : String) (site : Site) (v : Text) : Option World := do
  let (i,a) ← target h name site
  let (.normal true,b) ← Deletion.remove a i site.key | none
  let (j,c) ← target b name site
  let (.normal true,t) ← Objects.set getter c j site.key (.primitive (.text v)) (.object j) 3 | none
  return t

def Replaced (h : World) (name : String) (site : Site) (v : Text) (t : World) :=
  ∃ i a b j c, Target h name site i a ∧
    Deletion.Removed a i site.key (.normal true,b) ∧
    (∃ o, b.node i = some o ∧ o.own site.key = none) ∧ Target b name site j c ∧
    Objects.Set getter c j site.key (.primitive (.text v)) (.object j) 3 (.normal true,t)

theorem replaced (ok : replace h name site v = some t) : Replaced h name site v t := by
  obtain ⟨⟨i,a⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨del,deleted,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next b =>
    obtain ⟨⟨j,c⟩,second,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨out,written,done⟩ := Assign.bind_some_iff.mp rest
    split at done
    next u =>
      cases done
      have removed := Deletion.remove_iff.mp deleted
      obtain ⟨_,o,_,node,gone,_⟩ := removed.gone
      exact ⟨i,a,b,j,c,targeted first,removed,⟨o,node,gone⟩,targeted second,set_iff.mpr written⟩
    next => cases done
  next => cases rest

end JsProof.Test262.StringRawGetter
