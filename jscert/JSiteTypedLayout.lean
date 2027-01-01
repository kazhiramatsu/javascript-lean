import JSiteClosure
import JHeapInventory

/-!
Shape of states produced by helper computations, weaker than the
semantic state invariant. A missing key still has the concrete default.
Stored objects have record layout and environment entries have the
payload read by write_decl_env. This does not imply reachability,
allocation of any particular key, or preservation of linked references.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total Objects
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
set_option Elab.async false
set_option backward.match.sparseCases false

def Address (x : T) := ∃ i, x = loc i

def Record (x : T) := ∃ (a : Object) (c m : T), x = .node "object" [.obj a,c,m]

theorem Record.valid {x : T} (h : Record x) (ok : x.ok = true) : IsObj x := by
  obtain ⟨a,c,m,rfl⟩ := h
  refine ⟨a,c,m,rfl,?_⟩
  simpa [T.ok] using ok

theorem record_of_object {x : T} (h : IsObj x) : Record x := by
  obtain ⟨a,c,m,rfl,_⟩ := h
  exact ⟨a,c,m,rfl⟩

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
      obtain ⟨a,u,slots,rfl,_⟩ := shape
      exact ⟨Nat.lt_succ_self 1,a,units u,slots,rfl⟩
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
