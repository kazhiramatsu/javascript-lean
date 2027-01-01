import JBoundary
namespace JsProof.JSCert.Typed.Total.Heap
open Concrete Objects Values
set_option maxHeartbeats 500000
set_option maxRecDepth 16000
set_option backward.match.sparseCases false

/- The representation in JStore is a finite association list. Equality is
   the actual T comparator used by getKey. In particular, these lookup
   lemmas also apply to the sorted list produced by setSlot. -/

def first (p : T) := p.atN 0
def UniqueKeys (m : T) : Prop := (m.args.map first).Nodup

theorem lookup_of_member {xs : List T} {p : T} (uniq : (xs.map first).Nodup)
    (mem : p ∈ xs) : xs.find? (fun q => first q == first p) = some p := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    have u := List.nodup_cons.mp uniq
    rcases List.mem_cons.mp mem with same | tail
    · subst x
      exact List.find?_cons_of_pos ((T.beq_iff _ _).mpr rfl)
    · have ne : ¬ (first x == first p) = true := by
        intro eq
        exact u.1 (List.mem_map.mpr ⟨p,tail,((T.beq_iff _ _).mp eq).symm⟩)
      rw [List.find?_cons_of_neg (p := fun q => first q == first p) ne]
      exact ih u.2 tail

theorem getKey_member {m p : T} (uniq : UniqueKeys m) (mem : p ∈ m.args) (d : T) :
    getKey m (first p) d = p.atN 1 := by
  change ((m.args.find? (fun q => first q == first p)).map _).getD d = _
  rw [lookup_of_member uniq mem]
  rfl

theorem getKey_missing {m k : T} (h : k ∉ m.args.map first) (d : T) :
    getKey m k d = d := by
  have noneFound : m.args.find? (fun q => first q == k) = none := by
    apply List.find?_eq_none.mpr
    intro x mem eq
    exact h (List.mem_map.mpr ⟨x,mem,(T.beq_iff _ _).mp eq⟩)
  change ((m.args.find? (fun q => first q == k)).map _).getD d = _
  rw [noneFound]
  rfl

theorem getKey_preserved {m m' k : T} (uniq : UniqueKeys m')
    (same : ∀ p, first p = k → (p ∈ m'.args ↔ p ∈ m.args)) (d : T) :
    getKey m' k d = getKey m k d := by
  cases hit : m.args.find? (fun p => first p == k) with
  | some p =>
    have eq0 : (first p == k) = true := List.find?_some (p := fun q => first q == k) hit
    have eq := (T.beq_iff _ _).mp eq0
    have mem := (same p eq).mpr (List.mem_of_find?_eq_some hit)
    have value := getKey_member uniq mem d
    rw [eq] at value
    rw [value]
    change _ = ((m.args.find? (fun q => first q == k)).map _).getD d
    rw [hit]
    rfl
  | none =>
    have missing : k ∉ m.args.map first := by
      intro mem
      obtain ⟨p,pm,eq⟩ := List.mem_map.mp mem
      exact List.find?_eq_none.mp hit p pm ((T.beq_iff _ _).mpr eq)
    rw [getKey_missing missing]
    apply getKey_missing
    intro mem
    obtain ⟨p,pm,eq⟩ := List.mem_map.mp mem
    exact missing (List.mem_map.mpr ⟨p,(same p eq).mp pm,eq⟩)

theorem remove_member (m k p : T) :
    p ∈ (removeKey m k).args ↔ p ∈ m.args ∧ first p ≠ k := by
  change p ∈ m.args.filter (fun x => first x != k) ↔ _
  rw [List.mem_filter]
  simp only [bne, Bool.not_eq_true', ← Bool.not_eq_true, T.beq_iff]

theorem UniqueKeys.remove {m : T} (u : UniqueKeys m) (k : T) : UniqueKeys (removeKey m k) :=
  List.Nodup.sublist (List.Sublist.map first List.filter_sublist) u

theorem UniqueKeys.put {m : T} (u : UniqueKeys m) (k v : T) : UniqueKeys (putKey m k v) := by
  refine List.nodup_cons.mpr ⟨?_,u.remove k⟩
  intro mem
  obtain ⟨p,hit,eq⟩ := List.mem_map.mp mem
  exact ((remove_member m k p).mp hit).2 eq

theorem getKey_put (m k v d : T) : getKey (putKey m k v) k d = v := by
  have found : ((putKey m k v).args.find? (fun p => first p == k)) = some (pair k v) :=
    List.find?_cons_of_pos ((T.beq_iff _ _).mpr rfl)
  change (((putKey m k v).args.find? (fun p => first p == k)).map _).getD d = _
  rw [found]
  rfl

theorem getKey_other {m k q : T} (u : UniqueKeys m) (ne : q ≠ k) (v d : T) :
    getKey (putKey m k v) q d = getKey m q d := by
  apply getKey_preserved (u.put k v)
  intro p eq
  change p ∈ pair k v :: (removeKey m k).args ↔ _
  rw [List.mem_cons,remove_member]
  constructor
  · rintro (rfl | h)
    · exact (ne eq.symm).elim
    · exact h.1
  · exact fun h => .inr ⟨h,fun e => ne (eq.symm.trans e)⟩

def record (o : Object) (c m : T) := T.node "object" [.obj o,c,m]
def callKey := atom "object_call_"

theorem read_call (a : Object) (c m : T) :
    slot (record a c m) "object_call_" = getKey m callKey absent := by rfl

/-- Sorting may permute the entries. Uniqueness makes the stored value
    independent of that permutation. Omission is allowed only when the
    read after deleting the old entry already gives the requested value. -/
theorem slot_update {m : T} (u : UniqueKeys m) (a : Object) (c : T) (k : String) (v : T) :
    ∃ m', setSlot (record a c m) k v = record a c m' ∧ UniqueKeys m' ∧
      (∀ p ∈ m'.args, p = pair (atom k) v ∨ p ∈ m.args) ∧
      getKey m' callKey absent =
        if k = "object_call_" then v else getKey m callKey absent := by
  let b := removeKey m (atom k)
  let cmp := fun (x y : T) => decide ((x.atN 0).tag ≤ (y.atN 0).tag)
  let xs := (putKey m (atom k) v).args
  change ∃ m',
    (if slot (record a c b) k == v then record a c b
     else record a c (ls (xs.mergeSort cmp))) = _ ∧ _
  split
  next eq =>
    refine ⟨b,rfl,u.remove _,fun p h => .inr ((remove_member _ _ _).mp h).1,?_⟩
    split
    next same =>
      rw [← read_call a c b]
      exact (T.beq_iff _ _).mp (same ▸ eq)
    next ne =>
      apply getKey_preserved (u.remove _)
      intro p hp
      rw [remove_member]
      exact and_iff_left_of_imp fun _ e => ne (by
        have he := e.symm.trans hp
        simp only [callKey,atom,T.node.injEq] at he
        exact he.1)
  next =>
    let r := ls (xs.mergeSort cmp)
    have perm : r.args.Perm xs := List.mergeSort_perm xs cmp
    have uniq : UniqueKeys r := (perm.map first).nodup_iff.mpr (u.put (atom k) v)
    refine ⟨r,rfl,uniq,?_,?_⟩
    · intro p h
      have hp : p ∈ pair (atom k) v :: b.args := perm.mem_iff.mp h
      exact (List.mem_cons.mp hp).imp_right fun e => ((remove_member _ _ _).mp e).1
    · have eq : getKey r callKey absent = getKey (putKey m (atom k) v) callKey absent :=
        getKey_preserved uniq (fun _ _ => perm.mem_iff) _
      rw [eq]
      split
      next same =>
        rw [same]
        exact getKey_put _ _ _ _
      next ne =>
        apply getKey_other u
        intro h
        simp only [callKey,atom,T.node.injEq] at h
        exact ne h.1.symm

/-- The shape required for a slot update. No assumption about referents. -/
def Keyed (x : T) := ∃ a c m, x = record a c m ∧ UniqueKeys m

theorem Keyed.update {x : T} (h : Keyed x) (k : String) (v : T) :
    Keyed (setSlot x k v) ∧ slot (setSlot x k v) "object_call_" =
      if k = "object_call_" then v else slot x "object_call_" := by
  obtain ⟨a,c,m,rfl,u⟩ := h
  obtain ⟨m',eq,uniq,_,read⟩ := slot_update u a c k v
  rw [eq,read_call,read_call]
  exact ⟨⟨a,c,m',rfl,uniq⟩,read⟩

theorem Keyed.modify_call {x : T} (h : Keyed x) (f : Object → Object) :
    slot (modify x f) "object_call_" = slot x "object_call_" := by
  obtain ⟨a,c,m,rfl,_⟩ := h
  change slot (record (f a) c m) _ = _
  rw [read_call,read_call]

theorem Keyed.native_call {x : T} (h : Keyed x) (l : T) (ctor : Bool) :
    Keyed (nativeFn l ctor x) ∧
    slot (nativeFn l ctor x) "object_call_" = present (.node "call_prealloc" [l]) := by
  let c := if ctor then present (.node "construct_prealloc" [l]) else absent
  let i := if ctor then present (atom "builtin_has_instance_function") else absent
  obtain ⟨h1,r1⟩ := h.update "object_call_" (present (.node "call_prealloc" [l]))
  obtain ⟨h2,r2⟩ := h1.update "object_construct_" c
  obtain ⟨h3,r3⟩ := h2.update "object_has_instance_" i
  refine ⟨h3,?_⟩
  exact r3.trans ((ite_eq_right (by decide : "object_has_instance_" ≠ "object_call_")).trans
    (r2.trans ((ite_eq_right (by decide : "object_construct_" ≠ "object_call_")).trans
    (r1.trans (ite_eq_left rfl)))))

theorem Keyed.keep_call {x : T} (h : Keyed x) (k : String) (v : T) (ne : k ≠ "object_call_") :
    Keyed (setSlot x k v) ∧ slot (setSlot x k v) "object_call_" = slot x "object_call_" := by
  obtain ⟨updated,eq⟩ := h.update k v
  exact ⟨updated,eq.trans (ite_eq_right ne)⟩

end JsProof.JSCert.Typed.Total.Heap
