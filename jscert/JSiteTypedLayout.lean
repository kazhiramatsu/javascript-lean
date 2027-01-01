import JSiteClosure
import JHeapInventory

/-!
Shape of states produced by helper computations, weaker than the
semantic state invariant. A missing key still has the concrete default.
Stored objects have a textual class, key/value slot entries, and a readable
optional primitive payload. Environment entries have the payload read
by write_decl_env. This does not imply reachability,
allocation of any particular key, or preservation of linked references.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total Objects
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
set_option Elab.async false
set_option backward.match.sparseCases false

def Address (x : T) := ∃ i, x = loc i

def Payload (x : T) := x = absent ∨ ∃ v, x = present (.val v)

def Cells (m : T) := ∀ p ∈ m.args,
  1 < p.args.length ∧ (p.atN 0 = atom "object_prim_value_" → Payload (p.atN 1))

def Record (x : T) :=
  ∃ (a : Object) (u : List Nat) (m : T), x = .node "object" [.obj a,units u,m] ∧ Cells m

theorem Record.valid {x : T} (h : Record x) (ok : x.ok = true) : IsObj x := by
  obtain ⟨a,u,m,rfl,_⟩ := h
  refine ⟨a,units u,m,rfl,?_⟩
  simpa [T.ok] using ok

theorem Record.mapped {x : T} (h : Record x) : Mapped (x.atN 2) := by
  obtain ⟨a,u,m,rfl,cells⟩ := h
  exact fun p seen => (cells p seen).1

theorem Record.modified {x : T} (h : Record x) (f : Object → Object) : Record (modify x f) := by
  obtain ⟨a,u,m,rfl,valid⟩ := h
  exact ⟨f a,u,m,rfl,valid⟩

theorem Record.write {x : T} (h : Record x) {k : String} {v : T}
    (safe : k = "object_prim_value_" → Payload v) : Record (setSlot x k v) := by
  obtain ⟨a,u,m,rfl,valid⟩ := h
  let remaining := removeKey m (atom k)
  have kept : Cells remaining := fun p seen => valid p (List.mem_filter.mp seen).1
  let edited := ls ((pair (atom k) v :: remaining.args).mergeSort
    fun p q => decide ((p.atN 0).tag ≤ (q.atN 0).tag))
  have entries : Cells edited := by
    intro p seen
    rcases List.mem_cons.mp (List.mem_mergeSort.mp seen) with rfl|prior
    · exact ⟨Nat.lt_succ_self 1,fun eq => safe (congrArg T.tag eq)⟩
    · exact kept p prior
  unfold setSlot
  dsimp only
  split
  · exact ⟨a,u,remaining,rfl,kept⟩
  · exact ⟨a,u,edited,rfl,entries⟩

theorem Record.slots {x : T} (h : Record x) (kvs : List (String × T))
    (other : kvs.all (fun p => !(p.1 == "object_prim_value_")) = true) : Record (setSlots x kvs) := by
  induction kvs generalizing x with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨ne,remain⟩ := Bool.and_eq_true_iff.mp other
    apply ih _ remain
    apply Record.write h
    intro eq
    change (!(p.1 == "object_prim_value_")) = true at ne
    rw [eq,beq_self_eq_true] at ne
    cases ne

theorem Record.payload {x : T} (h : Record x) : Payload (slot x "object_prim_value_") := by
  obtain ⟨a,u,m,rfl,valid⟩ := h
  change Payload (getKey m (atom "object_prim_value_"))
  unfold getKey
  cases hit : m.args.find? (fun p => p.atN 0 == atom "object_prim_value_") with
  | none => exact .inl rfl
  | some p =>
    have eq := List.find?_some (p := fun q : T => q.atN 0 == atom "object_prim_value_") hit
    exact (valid p (List.mem_of_find?_eq_some hit)).2 ((T.beq_iff _ _).mp eq)

inductive EnvEntry : T → Prop where
  | rejected (k) : EnvEntry (.fault k)
  | decl (d) : EnvEntry (envDecl d)
  | object (l b) : Address l → EnvEntry (envObj l b)

def Table (P : T → Prop) (m : T) : Prop :=
  ∀ p ∈ m.args, 1 < p.args.length ∧ P (p.atN 1)

variable {P : T → Prop} {m l d s x : T}

theorem Table.mapped (h : Table P m) : Mapped m := fun p seen => (h p seen).1

theorem Table.put (h : Table P m) (key : T) (entry : P x) : Table P (putKey m key x) := by
  intro p member
  rcases List.mem_cons.mp member with rfl | prior
  · exact ⟨Nat.lt_succ_self 1,entry⟩
  · exact h p (List.mem_filter.mp prior).1

theorem Table.lookup (h : Table P m) (l d : T) : getKey m l d = d ∨ P (getKey m l d) := by
  unfold getKey
  cases found : m.args.find? (fun p => p.atN 0 == l) with
  | none => exact .inl rfl
  | some p => exact .inr (h p (List.mem_of_find?_eq_some found)).2

inductive Frame : T → Prop where
  | rejected (k) : Frame (.fault k)
  | live {o e : T} (i : Int) : Table Record o → Table EnvEntry e →
      Frame (.node "state" [o,e,.z i])

theorem bootFrame : Frame initial := by
  refine Frame.live 1 ?_ ?_
  · intro p member
    cases Heap.initial_contents.all member with
    | mk shape =>
      obtain ⟨a,u,m,rfl,_,slots⟩ := shape
      refine ⟨Nat.lt_succ_self 1,a,u,m,rfl,?_⟩
      intro entry seen
      obtain ⟨_,_,rfl,cell⟩ := slots.member entry seen
      refine ⟨Nat.lt_succ_self 1,?_⟩
      intro eq
      have same := (T.beq_iff _ _).mpr eq
      cases cell <;> first | exact .inr ⟨_,rfl⟩ | cases same
  · intro p member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨Nat.lt_succ_self 1,EnvEntry.object _ _ ⟨21,rfl⟩⟩

theorem Frame.isLive (h : Frame s) (ok : s.ok = true) :
    ∃ o e i, s = .node "state" [o,e,.z i] ∧ Table Record o ∧ Table EnvEntry e := by
  cases h with
  | rejected => simp [T.ok] at ok
  | live i a b => exact ⟨_,_,i,rfl,a,b⟩

theorem Frame.objectAt (h : Frame s) (found : (getObj s l).ok = true) : Record (getObj s l) := by
  cases h with
  | rejected => change (T.fault "dangling").ok = true at found; simp [T.ok] at found
  | @live o _ _ objects _ =>
    rcases objects.lookup l (.fault "dangling") with eq|ok
    · change (getKey o l (.fault "dangling")).ok = true at found
      rw [eq] at found
      simp [T.ok] at found
    · exact ok

theorem Frame.envAt (h : Frame s) (seen : getKey (s.atN 1) l ≠ absent) :
    EnvEntry (getKey (s.atN 1) l) := by
  cases h with
  | rejected => exact False.elim (seen rfl)
  | live _ _ env => exact (env.lookup _ _).resolve_left seen

theorem Frame.width (h : Frame s) : Mapped (s.atN 1) := by
  cases h with
  | rejected => exact fun _ member => False.elim (List.not_mem_nil member)
  | live _ _ env => exact env.mapped

theorem Frame.declared (h : Frame s) (l : T)
    (decl : (getKey (s.atN 1) l).tag = "env_record_decl") :
    0 < (getKey (s.atN 1) l).args.length := by
  have found : getKey (s.atN 1) l ≠ absent := by
    intro e
    rw [e] at decl
    exact (by decide : "None" ≠ "env_record_decl") decl
  have entry := h.envAt found
  generalize getKey (s.atN 1) l = x at entry decl ⊢
  cases entry with
  | rejected => simp [T.tag] at decl
  | decl => exact Nat.zero_lt_succ _
  | object => simp [envObj,T.tag] at decl

theorem Frame.write (h : Frame s) (ok : s.ok = true) (l : T) (object : Record x) :
    Frame (store s l x) := by
  obtain ⟨_,_,i,rfl,heap,env⟩ := h.isLive ok
  exact Frame.live i (heap.put l object) env

theorem Frame.assign (h : Frame s) (ok : s.ok = true) (l : T) (entry : EnvEntry x) :
    Frame (envWrite s l x) := by
  obtain ⟨_,_,i,rfl,heap,env⟩ := h.isLive ok
  exact Frame.live i heap (env.put l entry)

end JsProof.JSCert.Typed.Stored
