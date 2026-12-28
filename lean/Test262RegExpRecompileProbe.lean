import Test262RegExpRecompileDisplay

/-! Read the left property before evaluating new RegExp(...).
The ordinary scope has no shadowing properties. A positive comparison
of source or display follows from equal original slot strings. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpRecompile
open Objects
open Values (Text)
open RegExpSetSite (Literal)
open RegExpDisplay (Original Render)

def congruent (x y : Original) : Projection → Bool
  | .flags => decide (codes x = codes y)
  | .source | .display => decide (x = y)

theorem congruent_sound (ok : congruent x y k = true) (render : Render) :
    Projection.value render x k = Projection.value render y k := by
  cases k with
  | source | display =>
    have eq : x = y := of_decide_eq_true ok
    rw [eq]
  | flags => exact of_decide_eq_true ok

def compareProperty (m : Machine) (i : ObjectId) (k : Projection) (x : Literal) :
    Option Machine := do
  let p ← m.slots i
  if observes m i k then
    let (j,t) ← allocate m true x
    let q ← t.slots j
    if observes t j k && congruent (original p) (original q) k then some t else none
  else none

def Compared (m : Machine) (i : ObjectId) (k : Projection) (x : Literal) (t : Machine) :=
  ∃ p j q, m.slots i = some p ∧ Saw m i (original p) k ∧ Allocated m true x j t ∧
    t.slots j = some q ∧ Saw t j (original q) k ∧
    ∀ render : Render, Projection.value render (original p) k =
      Projection.value render (original q) k

theorem compared (ok : compareProperty m i k x = some t) : Compared m i k x t := by
  obtain ⟨p,slot,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next left =>
    obtain ⟨⟨j,u⟩,made,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨q,right,done⟩ := Assign.bind_some_iff.mp rest
    split at done
    next both =>
      cases done
      obtain ⟨path,eq⟩ := Bool.and_eq_true_iff.mp both
      exact ⟨p,j,q,slot,saw slot left,allocated made,right,saw right path,congruent_sound eq⟩
    next => cases done
  next => cases rest

def inspect (m : Machine) (i : ObjectId) (q : RegExpCell.Query) : Option Machine := do
  let p ← m.slots i
  let h ← RegExpCell.inspect language p.matcher i m.heap q
  return {m with heap := h}

def Inspected (m : Machine) (i : ObjectId) (q : RegExpCell.Query) (t : Machine) :=
  ∃ p, m.slots i = some p ∧ RegExpCell.Inspected language p.matcher i m.heap q t.heap ∧
    t.slots = m.slots

theorem inspected (ok : inspect m i q = some t) : Inspected m i q t := by
  obtain ⟨p,slot,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨h,run,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨p,slot,RegExpCell.inspected run,rfl⟩

end JsProof.Test262.RegExpRecompile
