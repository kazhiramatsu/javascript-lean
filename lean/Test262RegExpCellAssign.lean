import Test262RegExpCellSetup
import Test262RegExpCursorRun

/-! A literal assignment allocates a different object and writes
only the Script binding. Assigning lastIndex first resolves the
current receiver and updates that object without changing the binding. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCell
open Objects
open RegExpIterator (globalId)
open PrimitiveHome (key)
open StringScripts (getter)
open RegExpSetSite (Language Literal Entered createRx entered)
open RegExpExec (lastKey)
variable {α : Type} {m : Language α}

def assign (m : Language α) (r : Frame α) (name : Option String) (x : Literal) :
    Option (Frame α) := do
  let k ← name
  let (p,i,u) ← createRx m r.realm x
  if i ≠ globalId ∧ prior r ≠ .object i then
    let h ← GlobalVar.write globalId u.heap (key k) (prior r) (.object i)
    return ⟨{u with heap := h},some (p,i)⟩
  else none

def Assigned (m : Language α) (r : Frame α) (name : Option String) (x : Literal) (t : Frame α) :=
  ∃ k p i u, name = some k ∧ Entered m r.realm x p i u ∧
    prior r ≠ .object i ∧ t.current = some (p,i) ∧ t.realm.scope = u.scope ∧
    (∀ strict, GlobalVar.Assigned globalId getter strict u.heap (key k)
      (prior r) (.object i) t.realm.heap) ∧
    t.realm.heap.node i = some StringFlags.literal ∧
    ∀ j o, j ≠ globalId → r.realm.heap.node j = some o → t.realm.heap.node j = some o

theorem frame (ok : GlobalVar.write globalId h k old v = some t) (ne : j ≠ globalId) :
    t.node j = (h : StringScripts.World).node j := by
  obtain ⟨o,_,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact Heap.node_setNode_other _ ne _

theorem assigned (ok : assign m r name x = some t) : Assigned m r name x t := by
  obtain ⟨k,ref,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨p,i,u⟩,made,rest⟩ := Assign.bind_some_iff.mp rest
  dsimp only at rest
  split at rest
  next diff =>
    obtain ⟨h,set,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    have built := entered made
    exact ⟨k,p,i,u,ref,built,diff.2,rfl,rfl,GlobalVar.assigned getter set,
      (frame set diff.1).trans built.receiver,
      fun j o ne hit => (frame set ne).trans (built.frame _ _ hit)⟩
  next => cases rest

def position (r : Frame α) (name : Option String) (n : Nat) : Option (Frame α) := do
  let (_,i) ← resolve r name
  let t ← RegExpMatchReject.put r.realm.heap i lastKey (.primitive (.number (.ofNat n)))
  return {r with realm := {r.realm with heap := t}}

def Positioned (r : Frame α) (name : Option String) (n : Nat) (t : Frame α) :=
  ∃ p i, Resolved r name p i ∧ t.current = r.current ∧ t.realm.scope = r.realm.scope ∧
    Set getter r.realm.heap i lastKey (.primitive (.number (.ofNat n))) (.object i) 3
      (.normal true,t.realm.heap)

theorem positioned (ok : position r name n = some t) : Positioned r name n t := by
  obtain ⟨⟨p,i⟩,ref,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,set,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨p,i,resolved ref,rfl,rfl,RegExpMatchReject.written set⟩

end JsProof.Test262.RegExpCell
