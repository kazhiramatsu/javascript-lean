import Test262ArgumentEscapeConstruct

/-! The first two checks each construct a new object in the store left
by the previous operation. The last check retains a single object across
delete and the final read. Only a successful deletion reaches that read. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentEscape
open Objects DescriptorScripts

open Values

variable {strict : Bool} {p : Construction} {h t : Store} {ns : List Nat} {n : Nat}
  {s : Text} {k : Key}

def Saw (strict : Bool) (h : Store) (s : Text) (ns : List Nat) (k : Key) (n : Nat) (t : Store) : Prop :=
  ∃ i x, Built strict h s ns (.normal (.object i),t) ∧ Gets t i k x ∧
    strictEq x (num n) = true

theorem observe_iff : observe strict h s ns k n = some t ↔ Saw strict h s ns k n t := by
  constructor
  · intro ok
    obtain ⟨out,built,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,u,_,_,rfl⟩ := construct_iff.mp built
    obtain ⟨x,got,after⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨checked,saved⟩ := guard_then.mp after
    cases Option.some.inj saved
    exact ⟨_,_,construct_iff.mp built,read_iff.mp got,checked⟩
  · rintro ⟨i,x,built,got,checked⟩
    exact Assign.bind_some_iff.mpr ⟨_,construct_iff.mpr built,
      Assign.bind_some_iff.mpr ⟨_,read_iff.mpr got,guard_then.mpr ⟨checked,rfl⟩⟩⟩

def Removed (strict : Bool) (p : Construction) (h t : Store) : Prop :=
  ∃ i u x, Built strict h p.marker p.keptArgs (.normal (.object i),u) ∧
    Test262.Properties.delete u i (Assign.indexKey p.deleted) = some (.normal true,t) ∧
    Gets t i (Assign.indexKey p.queried) x ∧ strictEq x (num p.unexpected) = false

theorem last_iff : last strict p h = some t ↔ Removed strict p h t := by
  constructor
  · intro ok
    obtain ⟨out,built,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,u,_,_,rfl⟩ := construct_iff.mp built
    obtain ⟨v,deleted,post⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨x,got,after⟩ := Assign.bind_some_iff.mp post
    obtain ⟨checked,saved⟩ := guard_then.mp after
    cases Option.some.inj saved
    exact ⟨_,_,_,construct_iff.mp built,accepted_iff.mp deleted,read_iff.mp got,
      by rw [Bool.not_eq_true'] at checked; exact checked⟩
  · rintro ⟨i,u,x,built,deleted,got,checked⟩
    exact Assign.bind_some_iff.mpr ⟨_,construct_iff.mpr built,
      Assign.bind_some_iff.mpr ⟨t,accepted_iff.mpr deleted,
        Assign.bind_some_iff.mpr ⟨_,read_iff.mpr got,
          guard_then.mpr ⟨by rw [Bool.not_eq_true']; exact checked,rfl⟩⟩⟩⟩

def Construction.Sequence (p : Construction) (strict : Bool) (t : Store) : Prop :=
  ∃ a b, Saw strict initial p.marker p.sizeArgs Assign.lengthKey p.expectedSize a ∧
    Saw strict a p.marker p.readArgs (Assign.indexKey p.index) p.wanted b ∧ Removed strict p b t

theorem Construction.run_iff : p.run strict = some t ↔ p.Sequence strict t := by
  constructor
  · intro ok
    obtain ⟨a,first,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨b,second,third⟩ := Assign.bind_some_iff.mp rest
    exact ⟨_,_,observe_iff.mp first,observe_iff.mp second,last_iff.mp third⟩
  · rintro ⟨a,b,first,second,third⟩
    exact Assign.bind_some_iff.mpr ⟨a,observe_iff.mpr first,
      Assign.bind_some_iff.mpr ⟨b,observe_iff.mpr second,last_iff.mpr third⟩⟩

theorem Construction.Sequence.unique {u : Store} (one : p.Sequence strict t)
    (two : p.Sequence strict u) : t = u :=
  Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))

end JsProof.Test262.ArgumentEscape
