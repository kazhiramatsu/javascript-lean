import FlowTypedIndexQuery
import Test262TypedArrayIndexRealmRun

/-! Capture a live numeric descriptor into a register. A later reference
to the same binding reuses it. This also handles abstract action lists
that name different source keys. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayIndexRealmComposition
open TypedArrayIndexRealm
open Objects (Descriptor Key Object Heap)
open TypedArrayIndex (Snapshot)
open TypedArrayOrdinary (Store)
open Values (Text)
open Flow.Linear (Code machine effect expansion fetch require)
open TypedArrayFamily (Factory Features visits_iff Visits)
open Objects.TypedArrays (Element)
open Flow.Linear.Query (eval)
variable {live a : Snapshot} {key : Key} {d : Descriptor} {S : Type}

abbrev Register := Option (Key × Descriptor)

def Valid (live : Snapshot) : Register → Prop
  | none => True
  | some (k,x) => Captured live k x

def read (live : Snapshot) (key : Key) : Flow.Linear.Query.Op Descriptor :=
  fetch (TypedArrayUpdate.numeric key) fun n =>
    (TypedArrayIndexComposition.descriptor live n).bind fun slot => fetch slot .done

theorem read_iff : eval (read live key) = some d ↔ Captured live key d := by
  rw [read,Flow.Linear.Query.lookup]
  constructor
  · intro ran
    obtain ⟨n,route,last⟩ := Objects.Assign.bind_some_iff.mp ran
    rw [Flow.Linear.Query.bind,TypedArrayIndexComposition.descriptor_eq] at last
    have tag := TypedArrayUpdate.numeric_iff.mp route
    have found := (Flow.Linear.Query.read _).symm.trans (show
      eval (fetch (live.descriptor n) .done) = some d from last)
    refine ⟨n,tag,found,fun _ _ => ?_⟩
    rw [← found]
    exact TypedArrayIndex.own_iff.mpr (.numeric tag)
  · rintro ⟨n,tag,found,_⟩
    apply Objects.Assign.bind_some_iff.mpr
    refine ⟨n,TypedArrayUpdate.numeric_iff.mpr tag,?_⟩
    rw [Flow.Linear.Query.bind,TypedArrayIndexComposition.descriptor_eq,found]
    rfl

def remember (live : Snapshot) (prior : Register) (key : Key) : Flow.Linear.Query.Op Descriptor :=
  match prior with
  | none => read live key
  | some (k,x) => if key = k then .done x else read live key

theorem remember_iff {prior : Register} (ok : Valid live prior) :
    eval (remember live prior key) = some d ↔ Captured live key d := by
  cases prior with
  | none => exact read_iff
  | some pair =>
    obtain ⟨k,x⟩ := pair
    rw [remember]
    by_cases eq : key = k
    · subst k
      rw [ite_eq_left rfl]
      change some x = some d ↔ _
      rw [← read_iff,read_iff.mpr (show Captured live key x from ok)]
    · rw [ite_eq_right eq,read_iff]

def reserve (live : Snapshot) (prior : Register) : Operation → Flow.Linear.Query.Op Register
  | .define _ _ before _ => (remember live prior before).bind fun x => .done (some (before,x))
  | _ => .done prior

def collect (live : Snapshot) (prior : Register) :
    List Operation → Flow.Linear.Query.Op (List (Operation × Register))
  | [] => .done []
  | op :: rest =>
    (reserve live prior op).bind fun next =>
      (collect live next rest).bind fun tail => .done ((op,next) :: tail)

end JsProof.Test262.TypedArrayIndexRealmComposition
