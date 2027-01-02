import FlowDynamicActiveRequest
import Test262DynamicIntrinsic

/-!
The left cell holds the ordinary object heap. Capabilities use the
right cell. An ordinary write can replace a global binding without
changing the identity of the intrinsic constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.IntrinsicHeap
open Test262 Test262.DynamicIntrinsic
open DynamicActive (Batch)
open DynamicActive.Intrinsic (key read noGetter native)
open Flow (Runs)
open Flow.Linear (effect machine fetch)
abbrev Code := DynamicActiveComposition.Code Heap
variable {h t : Heap} {b c : Batch} {id obj : Nat} {name : String}

def load (id : Nat) (field : String) : Code Nat :=
  .read fun (h,b) => fetch (read h id (key field)) fun
    | (.normal (.object obj),t) => .write (t,b) (.done obj)
    | _ => .blocked "expected an object field"

theorem load_iff : Runs machine (load id name) (h,b) obj (t,c) ↔
    Objects.Get noGetter h id (key name) (.object id) 4 (.normal (.object obj),t) ∧ b = c := by
  rw [Flow.Linear.runs_iff,load,effect,Flow.Linear.lookup,Objects.get_iff]
  unfold DynamicActive.Intrinsic.read
  cases Objects.get noGetter h id (key name) (.object id) 4 with
  | none => exact ⟨fun bad => (nomatch bad),fun bad => nomatch bad.1⟩
  | some pair =>
    obtain ⟨r,u⟩ := pair
    cases r with
    | normal v =>
      cases v with
      | object value =>
        exact ⟨fun result => by cases result; exact ⟨rfl,rfl⟩,
          fun ⟨same,eq⟩ => by cases same; cases eq; rfl⟩
      | _ => exact ⟨fun bad => (nomatch bad),fun bad => nomatch bad.1⟩
    | _ => exact ⟨fun bad => (nomatch bad),fun bad => nomatch bad.1⟩

def allocate (o : Objects.Object) : Code Nat :=
  .read fun (h,b) => .write ((h.allocate o).2,b) (.done (h.allocate o).1)

theorem allocate_iff {o : Objects.Object} :
    Runs machine (allocate o) (h,b) id (t,c) ↔ h.allocate o = (id,t) ∧ b = c := by
  rw [Flow.Linear.runs_iff,allocate,effect,effect,effect]
  cases h.allocate o
  exact ⟨fun eq => by cases eq; exact ⟨rfl,rfl⟩,
    fun ⟨eq,same⟩ => by cases eq; cases same; rfl⟩

def assign (id : Nat) (field : String) (obj : Nat) : Code Unit :=
  .read fun (h,b) => fetch (Objects.set noGetter h id (key field) (.object obj) (.object id) 1)
    fun
    | (.normal true,t) => .write (t,b) (.done ())
    | _ => .blocked "setter did not succeed"

theorem assign_iff : Runs machine (assign id name obj) (h,b) () (t,c) ↔
    Objects.Set noGetter h id (key name) (.object obj) (.object id) 1 (.normal true,t) ∧ b = c := by
  rw [Flow.Linear.runs_iff,assign,effect,Flow.Linear.lookup,Objects.set_iff]
  cases Objects.set noGetter h id (key name) (.object obj) (.object id) 1 with
  | none => exact ⟨fun bad => (nomatch bad),fun bad => nomatch bad.1⟩
  | some pair =>
    obtain ⟨r,u⟩ := pair
    cases r with
    | normal v =>
      cases v with
      | true =>
        exact ⟨fun result => by cases result; exact ⟨rfl,rfl⟩,
          fun ⟨same,eq⟩ => by cases same; cases eq; rfl⟩
      | false => exact ⟨fun bad => (nomatch bad),fun bad => nomatch bad.1⟩
    | _ => exact ⟨fun bad => (nomatch bad),fun bad => nomatch bad.1⟩

def replace : Code Nat :=
  (load 11 "Promise").bind fun saved =>
    (allocate native).bind fun replacement =>
      (assign 11 "Promise" replacement).bind fun _ => .done saved

theorem replacement (b : Batch) : Runs machine replace (start,b) 4 (swapped,b) := by
  rw [replace,Runs.bind_iff]
  refine ⟨4,(start,b),load_iff.mpr ⟨replaced.saved,rfl⟩,Runs.bind_iff.mpr ?_⟩
  refine ⟨15,((start.allocate native).2,b),allocate_iff.mpr ⟨rfl,rfl⟩,Runs.bind_iff.mpr ?_⟩
  exact ⟨(),(swapped,b),assign_iff.mpr ⟨replaced.assigned,rfl⟩,Runs.done_iff.mpr ⟨rfl,rfl⟩⟩

theorem changed (b : Batch) : Runs machine (load 11 "Promise") (swapped,b) 15 (swapped,b) :=
  load_iff.mpr ⟨replaced.changed,rfl⟩

end JsProof.JSCert.Registered.IntrinsicHeap
