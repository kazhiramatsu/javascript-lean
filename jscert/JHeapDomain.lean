import JHeapInventory
namespace JsProof.JSCert.Typed.Total.Heap
open Concrete Objects Values
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.match.sparseCases false

theorem loc_inj {i j : Nat} : loc i = loc j ↔ i = j := by
  simp only [loc,T.val.injEq,Objects.Value.object.injEq]

theorem names_count : preNames.length = capacity := by rfl
theorem names_distinct : preNames.Nodup := by decide +kernel
theorem entries_count : initialObjects.length = capacity := by rfl

theorem pre_lookup {s : String} (hs : s ∈ preNames) :
    pre s = loc (preNames.idxOf s) := by
  unfold pre
  rw [ite_eq_left (List.idxOf_lt_length_iff.mpr hs)]

theorem pre_distinct {s t : String} (hs : s ∈ preNames) (ht : t ∈ preNames)
    (eq : pre s = pre t) : s = t := by
  rw [pre_lookup hs,pre_lookup ht] at eq
  have index := loc_inj.mp eq
  have get : ∀ x ∈ preNames, preNames[preNames.idxOf x]? = some x := by
    intro x mem
    have bound := List.idxOf_lt_length_iff.mpr mem
    rw [List.getElem?_eq_getElem bound, List.getElem_idxOf bound]
  have same := congrArg (fun i => preNames[i]?) index
  rw [get _ hs,get _ ht] at same
  exact Option.some.inj same

/-- List order in the concrete store differs from the order in preNames.
    The following permutation witness is checked against the actual keys. -/
private def indices : List Nat := [
  73,26,30,29,28,27,22,23,24,25,56,54,55,50,51,52,67,53,60,59,58,57,65,66,62,
  63,64,20,19,18,17,1,6,3,4,5,71,72,9,10,47,48,14,21,49,61,7,8,45,46,
  15,16,0,2,69,70,32,11,68,13,34,35,36,37,38,39,12,33,40,41,42,43,44,31]

private theorem actual_keys : initialObjects.map first = indices.map loc := by
  apply (T.sameList_iff _ _).mp
  decide +kernel

private theorem range_exact (i : Nat) : i ∈ indices ↔ i < capacity := by
  have fits : indices.all (fun n => decide (n < capacity)) = true := by decide +kernel
  have covers : (List.range capacity).all (fun n => decide (n ∈ indices)) = true := by decide +kernel
  constructor
  · intro h
    exact of_decide_eq_true (List.all_eq_true.mp fits i h)
  · intro h
    exact of_decide_eq_true (List.all_eq_true.mp covers i (List.mem_range.mpr h))

private theorem unique_locs {xs : List Nat} (h : xs.Nodup) : (xs.map loc).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons i xs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_,ih tail⟩
    intro inside
    obtain ⟨j,mem,eq⟩ := List.mem_map.mp inside
    exact out (loc_inj.mp eq ▸ mem)

theorem keys_distinct : UniqueKeys (initial.atN 0) := by
  change (initialObjects.map first).Nodup
  rw [actual_keys]
  exact unique_locs (by decide +kernel)

theorem key_domain (k : T) :
    k ∈ (initial.atN 0).args.map first ↔ ∃ i < capacity, k = loc i := by
  change k ∈ initialObjects.map first ↔ _
  rw [actual_keys,List.mem_map]
  constructor
  · rintro ⟨i,mem,eq⟩
    exact ⟨i,(range_exact _).mp mem,eq.symm⟩
  · rintro ⟨i,lt,rfl⟩
    exact ⟨i,(range_exact _).mpr lt,rfl⟩

theorem missing_key {k : T} (h : ¬ ∃ i < capacity, k = loc i) :
    getObj initial k = .fault "dangling" :=
  getKey_missing (fun mem => h ((key_domain k).mp mem)) _

theorem lookup {i : Nat} (hi : i < capacity) :
    Shape (loc i) (getObj initial (loc i)) := by
  obtain ⟨p,mem,key⟩ := List.mem_map.mp ((key_domain (loc i)).mpr ⟨i,hi,rfl⟩)
  have eq := getKey_member keys_distinct mem (.fault "dangling")
  rw [key] at eq
  unfold getObj
  rw [eq,← key]
  have row := initial_contents.all mem
  cases row with
  | mk h => exact h

theorem cell_clean {owner : T} (h : owner.ok = true) {k v} (ok : Cell owner k v) :
    v.ok = true := by
  cases ok <;> simp [present,absent,atom,rootLex,globalEnv,nilV,T.ok,ls,h]

theorem Shape.allocated {i : Nat} {x : T} (h : Shape (loc i) x) :
    IsObj x ∧ Mapped (x.atN 2) ∧ UniqueKeys (x.atN 2) := by
  obtain ⟨a,u,m,rfl,_,slots⟩ := h
  refine ⟨⟨a,units u,m,rfl,by simp [units,T.ok],?_⟩,slots.mapped,slots.unique⟩
  have clean : (ls m.args).ok = true := by
    simp only [ls,T.ok]
    apply List.all_eq_true.mpr
    intro p mem
    obtain ⟨k,v,rfl,cell⟩ := slots.member p mem
    have ok := cell_clean (by simp [loc,T.ok]) cell
    simp [pair,atom,T.ok,ok]
  exact (congrArg T.ok slots.list).trans clean

theorem allocated_iff (k : T) :
    IsObj (getObj initial k) ↔ ∃ i < capacity, k = loc i := by
  constructor
  · intro h
    by_cases existsIndex : ∃ i < capacity, k = loc i
    · exact existsIndex
    · have clean := h.clean
      rw [missing_key existsIndex] at clean
      simp [T.ok] at clean
  · rintro ⟨i,hi,rfl⟩
    exact (lookup hi).allocated.1

theorem pre_allocated {name : String} (mem : name ∈ preNames) :
    Shape (pre name) (getObj initial (pre name)) := by
  rw [pre_lookup mem]
  exact lookup (List.idxOf_lt_length_iff.mpr mem)

theorem heap_mapped : Mapped (initial.atN 0) := by
  intro p mem
  cases initial_contents.all mem
  exact Nat.lt_succ_self 1

end JsProof.JSCert.Typed.Total.Heap
