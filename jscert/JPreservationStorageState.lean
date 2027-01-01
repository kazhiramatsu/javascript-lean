import JPreservationStorage

/-!
The focused slot invariant holds throughout the initial heap and is
preserved by heap replacement and object writes. These operations
make no assumptions about the liveness of the supplied addresses.
-/
namespace JsProof.JSCert.Typed.Invariant.Storage
open Concrete Total Total.Heap Window
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {s o v : T}

theorem initial_safe : SafeState initial := by
  intro p mem
  cases initial_contents.all mem with
  | mk shape =>
    obtain ⟨_,_,_,rfl,_,slots⟩ := shape
    intro entry member
    obtain ⟨_,_,rfl,cell⟩ := slots.member entry member
    intro _
    cases cell <;> rfl

theorem SafeState.read (h : SafeState s) (l : T) : SafeObject (getObj s l) := by
  unfold getObj getKey
  cases found : (s.atN 0).args.find? (fun p => p.atN 0 == l) with
  | none => exact fun _ mem => False.elim (List.not_mem_nil mem)
  | some p => exact h p (List.mem_of_find?_eq_some found)

theorem SafeState.elsewhere (h : SafeState s) {i : Nat} (ne : i ≠ 0) (v : T) :
    SafeState (s.replaceAt i v) := by
  intro p mem
  rw [untouched _ _ ne] at mem
  exact h p mem

theorem SafeState.env (h : SafeState s) (l e : T) : SafeState (envWrite s l e) :=
  h.elsewhere (by decide) _

theorem SafeState.store (h : SafeState s) (key : T) (safe : SafeObject o) :
    SafeState (Concrete.store s key o) := by
  intro p mem
  unfold Concrete.store at mem
  rcases installed s (putKey (s.atN 0) key o) 0 with written | empty
  · rw [written] at mem
    rcases List.mem_cons.mp mem with rfl | prior
    · exact safe
    · exact h p (List.mem_filter.mp prior).1
  · rw [empty] at mem
    exact False.elim (List.not_mem_nil mem)

theorem safe_proto (o : T) : Fixed (slot o "object_proto_") := by
  unfold slot
  cases o.atN 0 with
  | obj a =>
    change Fixed ((a.prototype.map loc).getD nullV)
    cases a.prototype <;> rfl
  | _ => rfl

theorem no_raw_integer {i : Int} (fixed : Fixed v) : v ≠ .z i := by
  intro eq
  subst v
  cases fixed

end JsProof.JSCert.Typed.Invariant.Storage
