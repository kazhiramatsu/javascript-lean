import ObjectDescriptor
import ObjectProxyChecks

/-! OrdinaryDefineOwnProperty and its frame. A failed definition is
observable as false via Reflect, or as a TypeError via DefinePropertyOrThrow.
The input object is retained in either failed case. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Properties

def install (o : Object) (k : Key) (next : Descriptor) : Object :=
  if o.own k = some next then o else o.put k next

def define (o : Object) (k : Key) (d : Fields) : Option Object :=
  (validate o.extensible (o.own k) d).map (install o k)

def Applied (o : Object) (k : Key) (d : Fields) (after : Object) : Prop :=
  ∃ next, Allowed o.extensible (o.own k) d next ∧ install o k next = after

variable {o after : Object} {k : Key} {d : Fields}

theorem define_iff : define o k d = some after ↔ Applied o k d after := by
  unfold define Applied
  constructor
  · intro success
    cases h : validate o.extensible (o.own k) d with
    | none => rw [h] at success; cases success
    | some desc =>
      rw [h] at success
      exact ⟨desc,validate_iff.mp h,Option.some.inj success⟩
  · rintro ⟨desc,ok,rfl⟩
    rw [validate_iff.mpr ok]
    rfl

theorem rejected_iff : define o k d = none ↔ ¬ ∃ t, Applied o k d t := by
  constructor
  · rintro failure ⟨t,step⟩
    have h := define_iff.mpr step
    rw [failure] at h
    cases h
  · intro fail
    cases h : define o k d with
    | none => rfl
    | some t => exact False.elim (fail ⟨t,define_iff.mp h⟩)

theorem Applied.unique {other} (a : Applied o k d after) (b : Applied o k d other) :
    after = other :=
  Option.some.inj ((define_iff.mpr a).symm.trans (define_iff.mpr b))

theorem install_own (o : Object) (k : Key) (next : Descriptor) :
    (install o k next).own k = some next := by
  unfold install
  split
  · assumption
  · exact o.own_put k next

theorem Applied.result (a : Applied o k d after) :
    ∃ next, Allowed o.extensible (o.own k) d next ∧ after.own k = some next := by
  obtain ⟨next,ok,rfl⟩ := a
  exact ⟨next,ok,install_own o k next⟩

theorem Applied.frame (a : Applied o k d after) :
    after.prototype = o.prototype ∧ after.extensible = o.extensible ∧
      ∀ q, q ≠ k → after.own q = o.own q := by
  obtain ⟨next,_,rfl⟩ := a
  refine ⟨?_,?_,?_⟩
  · unfold install; split <;> rfl
  · unfold install; split <;> rfl
  · intro q ne
    unfold install
    split
    · rfl
    · exact o.own_put_other ne next

theorem Applied.ordered (a : Applied o k d after) :
    after.creationOrder =
      if (o.own k).isSome then o.creationOrder else o.creationOrder ++ [k] := by
  obtain ⟨next,_,rfl⟩ := a
  unfold install
  split
  · rename_i hit
    rw [hit]
    rfl
  · exact o.creationOrder_put k next

theorem Applied.distinct (a : Applied o k d after) (unique : o.Unique) : after.Unique := by
  obtain ⟨next,_,rfl⟩ := a
  unfold install
  split
  · exact unique
  · exact unique.put k next

theorem create_iff (missing : o.own k = none) :
    define o k d = some after ↔
      d.valid = true ∧ o.extensible = true ∧ o.put k d.complete = after := by
  rw [define_iff]
  unfold Applied
  rw [missing]
  constructor
  · rintro ⟨next,⟨ok,active,rfl⟩,rfl⟩
    exact ⟨ok,active,by simp only [install,missing,reduceCtorEq,ite_false]⟩
  · rintro ⟨ok,active,rfl⟩
    exact ⟨d.complete,⟨ok,active,rfl⟩,by simp only [install,missing,reduceCtorEq,ite_false]⟩

theorem update_iff {old : Descriptor} (hit : o.own k = some old) :
    define o k d = some after ↔ d.valid = true ∧ Permitted old (d.merge old) ∧
      install o k (d.merge old) = after := by
  rw [define_iff]
  unfold Applied
  rw [hit]
  constructor
  · rintro ⟨next,⟨ok,permission,rfl⟩,rfl⟩
    exact ⟨ok,permission,rfl⟩
  · rintro ⟨ok,permission,rfl⟩
    exact ⟨_,⟨ok,permission,rfl⟩,rfl⟩

theorem redefine_empty {old : Descriptor} (hit : o.own k = some old) :
    define o k {} = some o := by
  rw [update_iff hit,empty_merge]
  have ok : compatible old old = true := by
    cases old with
    | data x w e c => cases c <;> cases w <;> simp [compatible,Descriptor.configurable,Descriptor.enumerable]
    | accessor g s e c => cases c <;> simp [compatible,Descriptor.configurable,Descriptor.enumerable]
  exact ⟨rfl,(compatible_iff _ _).mp ok,by rw [install,hit,ite_eq_left rfl]⟩

theorem preserves_frozen {x : Value} {e : Bool}
    (hit : o.own k = some (.data x false e false)) (a : Applied o k d after) : after = o := by
  obtain ⟨_,permission,h⟩ := (update_iff hit).mp (define_iff.mpr a)
  rw [frozen_data permission,install,hit,ite_eq_left rfl] at h
  exact h.symm

theorem preserves_accessor {g s : Option ObjectId} {e : Bool}
    (hit : o.own k = some (.accessor g s e false)) (a : Applied o k d after) : after = o := by
  obtain ⟨_,permission,h⟩ := (update_iff hit).mp (define_iff.mpr a)
  rw [fixed_accessor permission,install,hit,ite_eq_left rfl] at h
  exact h.symm

-- A proxy cannot report a fixed configurable flag or a frozen value
-- unless the target already supplies the corresponding guarantee.
def Honest (old next : Descriptor) : Prop :=
  (old.configurable = true → next.configurable = true) ∧
  match old, next with
  | .data _ true _ false, .data _ false .. => False
  | _, _ => True

theorem proxy_iff (old next : Descriptor) :
    Proxies.compatible old next = true ↔ Permitted old next ∧ Honest old next := by
  cases old with
  | data x w e c =>
    cases next with
    | data y w' e' c' =>
      cases c <;> cases w <;> cases w' <;>
        simp [Proxies.compatible,Permitted,Honest,Descriptor.configurable]
    | accessor =>
      cases c <;> simp [Proxies.compatible,Permitted,Honest,Descriptor.configurable]
  | accessor g s e c =>
    cases next with
    | accessor =>
      cases c <;> simp [Proxies.compatible,Permitted,Honest,Descriptor.configurable]
    | data =>
      cases c <;> simp [Proxies.compatible,Permitted,Honest,Descriptor.configurable]

end JsProof.Objects.Properties
