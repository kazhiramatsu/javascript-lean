import JPreservationWitness

/-!
A focused representation invariant for raw value slots. The only heap
projection returning an optional value is object_prim_value_. Checking
every occurrence of that key makes permutation and replacement safe
without assuming uniqueness on an arbitrary intermediate store.
-/
namespace JsProof.JSCert.Typed.Invariant.Storage
open Concrete Total Total.Heap Window
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

def primitiveKey := "object_prim_value_"

def Fixed (x : T) := asVal x = x
def SafeEntry (p : T) := p.atN 0 = atom primitiveKey → Fixed ((p.atN 1).atN 0)
def SafeObject (o : T) := ∀ p ∈ (o.atN 2).args, SafeEntry p
def SafeState (s : T) := ∀ p ∈ (s.atN 0).args, SafeObject (p.atN 1)

variable {x y s k v o a : T}

theorem untouched (x v : T) {i j : Nat} (ne : i ≠ j) :
    (x.replaceAt i v).atN j = x.atN j := by
  change ((x.args.set i v)[j]?).getD _ = _
  rw [List.getElem?_set_ne ne]
  rfl

theorem installed (x v : T) (i : Nat) :
    (x.replaceAt i v).atN i = v ∨ (x.replaceAt i v).atN i = .fault "index" := by
  change ((x.args.set i v)[i]?).getD _ = _ ∨ ((x.args.set i v)[i]?).getD _ = _
  rw [List.getElem?_set,ite_eq_left rfl]
  split
  · exact .inl rfl
  · exact .inr rfl

theorem SafeObject.elsewhere (h : SafeObject o) {i : Nat} (ne : i ≠ 2) (v : T) :
    SafeObject (o.replaceAt i v) := by
  intro p mem
  rw [untouched _ _ ne] at mem
  exact h p mem

theorem SafeObject.replace (o : T) (valid : ∀ p ∈ x.args, SafeEntry p) :
    SafeObject (o.replaceAt 2 x) := by
  intro p mem
  rcases installed o x 2 with written | absent
  · rw [written] at mem
    exact valid p mem
  · rw [absent] at mem
    exact False.elim (List.not_mem_nil mem)

theorem SafeObject.modify (h : SafeObject o) (f : Objects.Object → Objects.Object) :
    SafeObject (Concrete.modify o f) := by
  unfold Concrete.modify
  split
  · exact h.elsewhere (by decide) _
  · exact fun _ mem => False.elim (List.not_mem_nil mem)

theorem SafeObject.write (h : SafeObject o) {key : String}
    (fresh : SafeEntry (pair (atom key) v)) : SafeObject (setSlot o key v) := by
  have kept : ∀ p ∈ (removeKey (o.atN 2) (atom key)).args, SafeEntry p :=
    fun p mem => h p (List.mem_filter.mp mem).1
  unfold setSlot
  dsimp only
  split
  · exact SafeObject.replace _ kept
  · apply SafeObject.replace
    intro p mem
    rcases List.mem_cons.mp (List.mem_mergeSort.mp mem) with rfl | prior
    · exact fresh
    · exact kept _ prior

theorem SafeObject.other (h : SafeObject o) {key : String} (other : key ≠ primitiveKey) (v : T) :
    SafeObject (setSlot o key v) := by
  apply h.write
  intro eq
  exact False.elim (other (congrArg T.tag eq))

theorem SafeObject.batch (h : SafeObject o) (keys : List (String × T))
    (other : keys.all (fun item => !(item.1 == primitiveKey)) = true) :
    SafeObject (setSlots o keys) := by
  induction keys generalizing o with
  | nil => exact h
  | cons item rest ih =>
    obtain ⟨ne,valid⟩ := Bool.and_eq_true_iff.mp other
    have diff : item.1 ≠ primitiveKey := by
      intro eq
      change (!(item.1 == primitiveKey)) = true at ne
      rw [eq,beq_self_eq_true] at ne
      cases ne
    exact ih (h.other diff _) valid

theorem SafeObject.primitive (h : SafeObject o) (value : Fixed v) :
    SafeObject (setSlot o primitiveKey (present v)) :=
  h.write (fun _ => value)

theorem SafeObject.read (h : SafeObject o) : Fixed ((slot o primitiveKey).atN 0) := by
  unfold slot
  cases o.atN 0 with
  | obj a =>
    change Fixed ((getKey (o.atN 2) (atom primitiveKey) absent).atN 0)
    unfold getKey
    cases select : (o.atN 2).args.find? (fun p => p.atN 0 == atom primitiveKey) with
    | none => rfl
    | some p =>
      have key : (p.atN 0 == atom primitiveKey) = true :=
        List.find?_some (p := fun v : T => v.atN 0 == atom primitiveKey) select
      exact h p (List.mem_of_find?_eq_some select) ((T.beq_iff _ _).mp key)
  | _ => rfl

end JsProof.JSCert.Typed.Invariant.Storage
