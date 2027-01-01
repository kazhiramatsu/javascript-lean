import JHeapKeys
namespace JsProof.JSCert.Typed.Total.Heap
open Concrete Objects Values
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.match.sparseCases false

/-- Preallocated addresses are numbered by preNames, independently of the
    order of the associations in initialObjects. -/
def capacity := 74

/-- Only the prototype edge decreases. Data and call edges may be cyclic.
    61 is Object.prototype, 13 and 16 are Error.prototype and Function.prototype. -/
def rank : T → Nat
  | .val (.object 61) => 0
  | .val (.object 13) | .val (.object 16) => 1
  | _ => 2

def Parent (owner : T) : Option Nat → Prop
  | none => owner = loc 61
  | some i => i < capacity ∧ rank (loc i) < rank owner

def acceptsParent (owner : T) : T → Bool
  | .val (.primitive .null) => owner == loc 61
  | .val (.object i) => decide (i < capacity) && decide (rank (loc i) < rank owner)
  | _ => false

def dataValue : Objects.Value → Bool
  | .object i => decide (i < capacity)
  | .primitive _ => true
  | .symbol _ => false

def acceptsData : T → Bool
  | .val v => dataValue v
  | _ => false

/-- All initial own properties are data descriptors. The repeated length
    installation on Array replaces an existing descriptor via Object.put. -/
structure Data (owner : T) (o : Object) : Prop where
  parent : Parent owner o.prototype
  unique : o.Unique
  own : ∀ k d, o.own k = some d →
    ∃ u v b, k = .string u ∧ d = .data v b false b ∧ dataValue v = true

theorem Data.put {owner : T} {o : Object} (h : Data owner o) (u : List Nat)
    (v : Objects.Value) (b : Bool) (hv : dataValue v = true) :
    Data owner (o.put (.string u) (.data v b false b)) := by
  refine ⟨h.parent,h.unique.put _ _,?_⟩
  intro k d eq
  by_cases hit : k = .string u
  · subst k
    rw [Object.own_put] at eq
    exact ⟨u,v,b,rfl,(Option.some.inj eq).symm,hv⟩
  · rw [Object.own_put_other _ hit] at eq
    exact h.own k d eq

/-- Exhaustive initial slot shapes. In particular, invocation slots refer
    back to their own object, and the only scope is the global environment. -/
inductive Cell (owner : T) : String → T → Prop where
  | call : Cell owner "object_call_" (present (.node "call_prealloc" [owner]))
  | ctor : Cell owner "object_construct_" (present (.node "construct_prealloc" [owner]))
  | hasInstance : Cell owner "object_has_instance_" (present (atom "builtin_has_instance_function"))
  | noCtor : Cell owner "object_construct_" absent
  | noInstance : Cell owner "object_has_instance_" absent
  | scope : Cell owner "object_scope_" (present rootLex)
  | formals : Cell owner "object_formal_parameters_" (present nilV)
  | boxed (d : Datum) : Cell owner "object_prim_value_" (present (.val (.primitive d)))

structure Slots (owner m : T) : Prop where
  list : m = ls m.args
  unique : UniqueKeys m
  member : ∀ p ∈ m.args, ∃ k v, p = pair (atom k) v ∧ Cell owner k v

theorem Slots.mapped {owner m : T} (h : Slots owner m) : Mapped m := by
  intro p hp
  obtain ⟨_,_,rfl,_⟩ := h.member p hp
  exact Nat.lt_succ_self 1

theorem Slots.lookup {owner m : T} (h : Slots owner m) (k : String) (d : T) :
    getKey m (atom k) d = d ∨ Cell owner k (getKey m (atom k) d) := by
  by_cases existsKey : atom k ∈ m.args.map first
  · obtain ⟨p,mem,key⟩ := List.mem_map.mp existsKey
    obtain ⟨name,v,eq,ok⟩ := h.member p mem
    have found := getKey_member h.unique mem d
    rw [key,eq] at found
    rw [eq] at key
    change atom name = atom k at key
    have e : name = k := congrArg T.tag key
    subst name
    rw [found]
    exact .inr ok
  · exact .inl (getKey_missing existsKey d)

def Shape (owner x : T) : Prop :=
  ∃ (o : Object) (u : List Nat) (m : T),
    x = record o (units u) m ∧ Data owner o ∧ Slots owner m

variable {owner x : T}

theorem Shape.keyed (h : Shape owner x) : Keyed x := by
  obtain ⟨a,u,m,rfl,_,slots⟩ := h
  exact ⟨a,units u,m,rfl,slots.unique⟩

theorem Shape.extensible (h : Shape owner x) (b : Bool) :
    Shape owner (modify x (fun a => {a with extensible := b})) := by
  obtain ⟨a,u,m,rfl,data,slots⟩ := h
  exact ⟨{a with extensible := b},u,m,rfl,⟨data.parent,data.unique,data.own⟩,slots⟩

private theorem updated_list {a c m k v m'} (eq : setSlot (record a c m) k v = record a c m') :
    m' = ls m'.args := by
  unfold setSlot at eq
  dsimp only at eq
  split at eq
  · have h := congrArg (fun x => x.atN 2) eq
    change removeKey m (atom k) = m' at h
    rw [← h]
    rfl
  · have h := congrArg (fun x => x.atN 2) eq
    change _ = m' at h
    rw [← h]
    rfl

theorem Shape.set (h : Shape owner x) {k v} (ok : Cell owner k v) : Shape owner (setSlot x k v) := by
  obtain ⟨a,u,m,rfl,data,slots⟩ := h
  obtain ⟨m',eq,unique,entries,_⟩ := slot_update slots.unique a (units u) k v
  refine ⟨a,u,m',eq,data,updated_list eq,unique,?_⟩
  intro p mem
  rcases entries p mem with new | old
  · exact ⟨k,v,new,ok⟩
  · exact slots.member p old

theorem Shape.native (h : Shape owner x) (ctor : Bool) : Shape owner (nativeFn owner ctor x) := by
  cases ctor
  · exact ((h.set .call).set .noCtor).set .noInstance
  · exact ((h.set .call).set .ctor).set .hasInstance

theorem Shape.strict (h : Shape owner x) :
    Shape owner (setSlots x
      [("object_scope_",present rootLex),("object_formal_parameters_",present nilV)]) :=
  (h.set .scope).set .formals

theorem Shape.data (h : Shape owner x) (u : List Nat) {v : Objects.Value} (b : Bool)
    (hv : dataValue v = true) :
    Shape owner (modify x (fun a => a.put (.string u) (.data v b false b))) := by
  obtain ⟨a,c,m,rfl,d,slots⟩ := h
  exact ⟨_,c,m,rfl,d.put u v b hv,slots⟩

theorem fresh (owner p : T) (c : List Nat) (hp : acceptsParent owner p = true) :
    Shape owner (newObject p (units c)) := by
  have empty : Slots owner nilV := ⟨rfl,List.nodup_nil,by intro x h; cases h⟩
  cases p with
  | val v =>
    cases v with
    | object i =>
      simp only [acceptsParent,Bool.and_eq_true,decide_eq_true_eq] at hp
      exact ⟨{prototype := some i},c,nilV,rfl,
        ⟨hp,List.nodup_nil,by intro _ _ h; cases h⟩,empty⟩
    | primitive d =>
      cases d <;> simp only [acceptsParent,Bool.false_eq_true] at hp
      exact ⟨{},c,nilV,rfl,
        ⟨(T.beq_iff _ _).mp hp,List.nodup_nil,by intro _ _ h; cases h⟩,empty⟩
    | symbol => cases hp
  | _ => cases hp

theorem builtin_shape (owner p : T) (c : String) (xs : List (String × T × Bool))
    (hp : acceptsParent owner p = true)
    (ok : xs.all (fun entry => acceptsData entry.2.1) = true) :
    Shape owner (builtin p (text c) xs) := by
  unfold builtin
  have base : Shape owner (newObject p (text c)) := fresh _ _ _ hp
  generalize newObject p (text c) = obj at base ⊢
  induction xs generalizing obj with
  | nil => exact base
  | cons x xs ih =>
    obtain ⟨key,val,b⟩ := x
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨h,tail⟩ := ok
    cases val <;> simp only [acceptsData,Bool.false_eq_true] at h
    apply ih tail
    exact base.data _ b h

end JsProof.JSCert.Typed.Total.Heap
