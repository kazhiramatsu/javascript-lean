import JHeapDomain
namespace JsProof.JSCert.Typed.Total.Heap
open Concrete Objects Values
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.match.sparseCases false


/-- Object references are checked with JStore.getObj, without recursing
    through the target. Cyclic graphs of properties or slots are allowed. -/
def LiveValue (s : T) : Objects.Value → Prop
  | .object i => IsObj (getObj s (loc i))
  | .primitive _ => True
  | .symbol _ => False

def LiveAccessor (s : T) : Option Nat → Prop
  | none => True
  | some i => IsObj (getObj s (loc i)) ∧ ∃ f, callSlot s (loc i) = present f

def LiveDescriptor (s : T) : Descriptor → Prop
  | .data v _ _ _ => LiveValue s v
  | .accessor g w _ _ => LiveAccessor s g ∧ LiveAccessor s w

structure LiveObject (s : T) (o : Object) : Prop where
  unique : o.Unique
  prototype : ∀ j, o.prototype = some j → IsObj (getObj s (loc j))
  own : ∀ k d, o.own k = some d → LiveDescriptor s d

/- The initial concrete tree contains no partial attribute records or
    error markers. Its integers include the allocator and global index.
    The separate environment invariant checks lexical references. -/
mutual
  def Linked (s : T) : T → Prop
    | .val v => LiveValue s v
    | .z _ => True
    | .attr d => LiveDescriptor s d
    | .obj o => LiveObject s o
    | .fields _ | .fault _ => False
    | .node _ xs => LinkedAll s xs
  termination_by structural t => t

  def LinkedAll (s : T) : List T → Prop
    | [] => True
    | x::xs => Linked s x ∧ LinkedAll s xs
  termination_by structural xs => xs
end

theorem LinkedAll.of_mem {s : T} {xs : List T} (h : ∀ p ∈ xs, Linked s p) :
    LinkedAll s xs := by
  induction xs with
  | nil => simp only [LinkedAll]
  | cons x xs ih =>
    rw [LinkedAll]
    exact ⟨h x (.head _),ih (fun p mem => h p (.tail x mem))⟩

theorem value_closed {v} (hv : dataValue v = true) : LiveValue initial v := by
  cases v with
  | object j =>
    exact (lookup (of_decide_eq_true hv : j < capacity)).allocated.1
  | primitive => trivial
  | symbol => cases hv

theorem Data.live {owner : T} {o : Object} (h : Data owner o) :
    LiveObject initial o := by
  refine ⟨h.unique,?_,?_⟩
  · intro j eq
    have hp := h.parent
    rw [eq] at hp
    exact (lookup (show j < capacity from hp.1)).allocated.1
  · intro k d hit
    obtain ⟨_,v,b,_,rfl,hv⟩ := h.own k d hit
    exact value_closed hv

/-- No inaccessible shadow descriptors can hide behind a successful read. -/
theorem own_of_member {o : Object} {k : Key} {d : Descriptor} (h : o.Unique)
    (mem : (k,d) ∈ o.properties) : o.own k = some d := by
  rcases o with ⟨parent,ext,xs⟩
  change (xs.map Prod.fst).Nodup at h
  change _ ∈ xs at mem
  induction xs with
  | nil => cases mem
  | cons p xs ih =>
    rcases p with ⟨j,v⟩
    obtain ⟨outside,tail⟩ := List.nodup_cons.mp h
    change (if k = j then some v else (Object.mk parent ext xs).own k) = some d
    rcases List.mem_cons.mp mem with same | rest
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact ite_eq_left rfl
    · have ne : k ≠ j := fun eq => outside (List.mem_map.mpr ⟨(k,d),rest,eq⟩)
      rw [ite_eq_right ne]
      exact ih tail rest

theorem LiveObject.member {s o} (h : LiveObject s o) {k d} (mem : (k,d) ∈ o.properties) :
    LiveDescriptor s d := h.own k d (own_of_member h.unique mem)

theorem Cell.linked {i : Nat} (hi : i < capacity) {k v} (ok : Cell (loc i) k v) :
    Linked initial v := by
  have real : IsObj (getObj initial (.val (.object i))) := (lookup hi).allocated.1
  cases ok <;> simp [Linked,LinkedAll,LiveValue,loc,rootLex,globalEnv,atom,ls,present,nilV,
    absent,real]

theorem Slots.linked {i : Nat} (hi : i < capacity) {m} (slots : Slots (loc i) m) :
    Linked initial m := by
  rw [slots.list,ls,Linked]
  apply LinkedAll.of_mem
  intro p mem
  obtain ⟨k,v,rfl,h⟩ := slots.member p mem
  simp only [pair,atom,Linked,LinkedAll,h.linked hi,and_true]

theorem Shape.linked {i : Nat} (hi : i < capacity) {x} (h : Shape (loc i) x) :
    Linked initial x := by
  obtain ⟨o,u,m,rfl,data,slots⟩ := h
  simp only [record,units,Linked,LinkedAll,LiveValue,slots.linked hi,data.live,and_true]

private theorem heap_linked : Linked initial (ls initialObjects) := by
  rw [ls,Linked]
  apply LinkedAll.of_mem
  intro p mem
  have key := (key_domain (first p)).mp (List.mem_map.mpr ⟨p,mem,rfl⟩)
  cases initial_contents.all mem with
  | @mk k x shape =>
    obtain ⟨i,hi,eq⟩ := key
    change k = loc i at eq
    subst k
    have hl : Linked initial (loc i) := by
      rw [loc,Linked,LiveValue]
      exact (lookup hi).allocated.1
    simp only [pair,Linked,LinkedAll,hl,shape.linked hi,and_true]

theorem initial_linked : Linked initial initial := by
  have h : Linked initial (pre "prealloc_global") := by
    change Linked initial (.val (.object 21))
    rw [Linked,LiveValue]
    exact (lookup (by decide : 21 < capacity)).allocated.1
  change Linked initial (.node "state" [ls initialObjects,
    ls [pair globalEnv (envObj (pre "prealloc_global") no)],.z 1])
  rw [Linked,LinkedAll]
  refine ⟨heap_linked,?_⟩
  simp only [ls,pair,envObj,globalEnv,no,flag,LinkedAll,Linked,LiveValue,h,and_true]

theorem data_at {i : Nat} (hi : i < capacity) {o : Object}
    (hit : (getObj initial (loc i)).atN 0 = .obj o) : Data (loc i) o := by
  obtain ⟨a,u,m,eq,data,_⟩ := lookup hi
  rw [eq] at hit
  change T.obj a = .obj o at hit
  exact T.obj.inj hit ▸ data

theorem no_accessor {i : Nat} (hi : i < capacity) {o : Object}
    (hit : (getObj initial (loc i)).atN 0 = .obj o) (k : Key) (g w : Option Nat)
    (e c : Bool) : o.own k ≠ some (.accessor g w e c) := by
  intro h
  obtain ⟨_,_,_,_,impossible,_⟩ := (data_at hi hit).own k _ h
  cases impossible

theorem data_target {i j : Nat} (hi : i < capacity) {o : Object}
    (hit : (getObj initial (loc i)).atN 0 = .obj o) {k w e c}
    (h : o.own k = some (.data (.object j) w e c)) :
    Shape (loc j) (getObj initial (loc j)) := by
  have live := (data_at hi hit).live.own _ _ h
  obtain ⟨n,lt,eq⟩ := (allocated_iff (loc j)).mp live
  exact lookup ((loc_inj.mp eq).symm ▸ lt)

def prototype (i : Nat) := slot (getObj initial (loc i)) "object_proto_"

theorem prototype_edge {i j : Nat} (hi : i < capacity) (h : prototype i = loc j) :
    j < capacity ∧ rank (loc j) < rank (loc i) := by
  obtain ⟨a,u,m,eq,data,_⟩ := lookup hi
  have parent := data.parent
  rw [prototype,eq] at h
  change (a.prototype.map loc).getD nullV = loc j at h
  cases hp : a.prototype with
  | none => rw [hp] at h; cases h
  | some n =>
    rw [hp] at parent h
    have same : n = j := loc_inj.mp h
    subst n
    exact parent

theorem prototype_null {i : Nat} (hi : i < capacity) : prototype i = nullV ↔ i = 61 := by
  obtain ⟨a,u,m,eq,data,_⟩ := lookup hi
  have parent := data.parent
  rw [prototype,eq]
  change (a.prototype.map loc).getD nullV = nullV ↔ _
  cases hp : a.prototype with
  | none =>
    rw [hp] at parent
    exact ⟨fun _ => loc_inj.mp parent,fun _ => rfl⟩
  | some n =>
    rw [hp] at parent
    refine ⟨?_,?_⟩
    · intro h
      cases h
    intro e
    subst i
    exact False.elim (Nat.not_lt_zero _ parent.2)

theorem rank_bound (i : Nat) : rank (loc i) ≤ 2 := by
  unfold rank loc
  split <;> decide

/-- After two object edges the next read must return null. -/
theorem prototype_depth {i j k : Nat} (hi : i < capacity)
    (firstEdge : prototype i = loc j) (secondEdge : prototype j = loc k) :
    k = 61 ∧ prototype k = nullV := by
  obtain ⟨hj,less⟩ := prototype_edge hi firstEdge
  obtain ⟨hk,smaller⟩ := prototype_edge hj secondEdge
  have bound := rank_bound i
  have zero : rank (loc k) = 0 := by omega
  have root : k = 61 := by
    unfold rank loc at zero
    split at zero <;> first | contradiction | exact loc_inj.mp (by assumption)
  exact ⟨root,(prototype_null hk).mpr root⟩

private theorem Cell.native {l k v} (h : Cell l k v) (hk : k = "object_call_") :
    v = present (.node "call_prealloc" [l]) := by
  cases h <;> simp at hk ⊢

theorem call_self {i : Nat} (hi : i < capacity) :
    callSlot initial (loc i) = absent ∨
    callSlot initial (loc i) = present (.node "call_prealloc" [loc i]) := by
  obtain ⟨a,u,m,eq,_,slots⟩ := lookup hi
  rw [callSlot,ite_eq_left (by rfl),eq,read_call]
  rcases slots.lookup "object_call_" absent with miss | live
  · exact .inl miss
  · exact .inr (live.native rfl)

end JsProof.JSCert.Typed.Total.Heap
