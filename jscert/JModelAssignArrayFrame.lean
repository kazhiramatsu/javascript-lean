import JModelAssignArrayShape
import ObjectAssignFrame

/-! Induct on the executed prefix, with the remaining requests still
directed to the same target. A normal request keeps the array brand,
the key order binding and every node other than the target. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayTransfer
open Objects (Heap Object ObjectId Descriptor Key)
open Objects.Assign (program lengthKey indexKey)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist runs_iff)
open Flow.Linear.Commands (receipt exact_run)
open Flow.PropertyTransfer (Handler Handles)
open Test262.ArrayAssignments (V Realm isArray named methods)
variable {i : ObjectId} {h u t : Realm} {k : Key} {v : V}

open Objects.Assign (Request Directed directed_target Plan Event)
open TransferVM (Prefix)
variable {A B : Type} {p q : Plan A} {xs : List Event}

structure Frame (i : ObjectId) (h t : Realm) : Prop where
  array : isArray t i = true
  extra : h.extra = t.extra
  other : ∀ j, j ≠ i → t.node j = h.node j

theorem stationary_frame (array : isArray h i = true) (eq : h = t) : Frame i h t := by
  cases eq
  exact ⟨array,rfl,fun _ _ => rfl⟩

theorem one {req : Request B} {a : B} (array : isArray h i = true) (to : req.directed i)
    (hit : Runs machine (port req) h (.normal a) t) : Frame i h t := by
  rw [TransferVM.request handles] at hit
  cases req with
  | box => cases hit
  | keys id => exact stationary_frame array (issued hit).1
  | own id k => exact stationary_frame array (own hit)
  | read id k => exact stationary_frame array (read hit)
  | write id k v =>
    change id = i at to
    cases to
    obtain ⟨mark,same,frame⟩ := brand array hit
    exact ⟨mark,same,frame⟩

theorem frame (array : isArray h i = true) (dir : Directed i p)
    (past : Prefix port h p xs t q) : Frame i h t ∧ Directed i q := by
  induction past with
  | empty => exact ⟨stationary_frame array rfl,dir⟩
  | more hit _ ih =>
    cases dir with
    | step towards all =>
      have now := one array towards hit
      obtain ⟨rest,still⟩ := ih now.array (all _)
      exact ⟨⟨rest.array,now.extra.trans rest.extra,
        fun j ne => (rest.other j ne).trans (now.other j ne)⟩,still⟩

theorem at_write {sources j next} (array : isArray h i = true)
    (past : Prefix port h (program (.object i) sources) xs u (.step (.write j k v) next)) :
    Frame i h u ∧ j = i := by
  obtain ⟨kept,dir⟩ := frame array (directed_target i sources) past
  cases dir with
  | step toward _ => exact ⟨kept,toward⟩

end JsProof.JSCert.Registered.ArrayTransfer
