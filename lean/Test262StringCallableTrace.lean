import Test262StringCallableDescriptor

/-! Primitive protocol lookup leaves the tick history unchanged.
Each successful callback adds one tick for the body and none for its
toString. The count proof applies to any successful callback prefix. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringCallable
open Objects
open Values (Text)
open StringScripts (World)
open Strings.Replacement (Mode)

def symbol := Key.symbol (StringEdition.symbol .replace)
def request (m : Mode) (s q : Text) := StringCallback.request fn m s q

theorem getterStable {h t : World} {i : ObjectId}
    (ok : Get StringScripts.getter h i k receiver 3 (.normal v,t)) : t = h := by
  obtain ⟨hit,_,read⟩ := ok
  generalize hit.map Found.descriptor = d at read
  cases read <;> rfl

theorem lookup {t : World}
    (get : StringCast.primitive base (text q) symbol = some (.normal .undef,t)) :
    t.extra.ticks = [] := by
  change (if StringEdition.supported (.text q) then
    StringCallback.primitiveGet base (text q) symbol else none) = _ at get
  split at get
  next good =>
    obtain ⟨box,i,made,_,read⟩ := StringCallback.primitive_read get
    obtain ⟨o,j,u,_,wrapped,_,state⟩ := Boxing.wrapped StringEdition.boxing base
      (StringEdition.boxable good) (mode := .valueOf) trivial
    cases Option.some.inj ((Boxing.run_iff.mpr made).symm.trans wrapped)
    rw [getterStable read]
    change u.extra.ticks = []
    rw [state]
    rfl
  next => cases get

theorem gate {t : World} (m : Mode) (s : Text) (b : Body)
    (get : StringCast.primitive base (text q) symbol = some (.normal .undef,t)) :
    Strings.Protocol.Executed .es2025 (ops b) (request m s q).input base (.normal none,t) := by
  apply Strings.Protocol.run_iff.mp
  cases m <;> rw [Strings.Protocol.earlier rfl (fun _ bad => by cases bad) rfl] <;>
    change Strings.Protocol.bind (StringCast.primitive base (text q) symbol) _ = _ <;>
    rw [get] <;> rfl

theorem one {h t : World} (good : Strings.allowed b.result = true)
    (ok : Strings.Functional.Applied (library b) (job s q) h i (.normal v,t)) :
    t.extra.ticks = "called" :: h.extra.ticks ∧ t.nodes = h.nodes ∧ v = b.result := by
  obtain ⟨x,u,call,coerced⟩ := Strings.Functional.normal ok
  change (library b).conversion.call h (.object fn) .undef _ = _ at call
  rw [invoked] at call
  obtain ⟨u',bump,finish⟩ := Assign.bind_some_iff.mp call
  cases finish
  have eq := (Strings.MatchCreation.primitive good (library b) u).symm.trans
    (Strings.coerce_iff.mpr coerced)
  cases eq
  exact ⟨(StringScripts.incremented bump).1,(StringScripts.incremented bump).2,rfl⟩

theorem counted {h t : World} (good : Strings.allowed b.result = true)
    (past : Strings.Functional.Prior (library b) (job s q) h indices t) :
    t.extra.count "called" = h.extra.count "called" + indices.length ∧
    t.extra.count "poisoned" = h.extra.count "poisoned" ∧ t.nodes = h.nodes := by
  induction past with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | @step start _ _ next _ _ step _ ih =>
    obtain ⟨ticks,nodes,_⟩ := one good step
    have first : next.extra.count "called" = start.extra.count "called" + 1 := by
      rw [StringScripts.State.count,ticks];rfl
    have second : next.extra.count "poisoned" = start.extra.count "poisoned" := by
      rw [StringScripts.State.count,ticks];rfl
    exact ⟨by rw [ih.1,first,Nat.add_assoc,Nat.add_comm 1];rfl,
      ih.2.1.trans second,ih.2.2.trans nodes⟩

end JsProof.Test262.StringCallable
