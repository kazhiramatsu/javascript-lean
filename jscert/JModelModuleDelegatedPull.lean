import Test262DynamicYieldStar
import FlowEffect

/-!
A suspended yield* has no host effect. The pull exhausting the array
sends the single host request through a Flow request frame. A missing
host transition blocks at that point, while elements and completed
iterators remain observable even when the host refuses every request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.DelegatedPull
open Test262.DynamicYieldStar
open Flow (Plan Runs Expansion plain)
open Values (Text)
variable {α : Type} {host : Host α} {s t : α} {g k : Global}
abbrev Code (α : Type) := Plan (Global × α) Text Unit

def serve (host : Host α) : Expansion (Global × α) Text Unit := fun name =>
  .action (fun (g,s) => (host name s).map fun t => ((),g,t)) "loader unavailable"

theorem send_iff {name : Text} :
    Runs (plain (serve host)) (.send name) (g,s) () (k,t) ↔
      g = k ∧ host name s = some t := by
  rw [Runs.send_iff]
  change True ∧ Runs _ (.action _ _) _ _ _ ↔ _
  rw [true_and,Runs.action_iff]
  dsimp only
  cases host name s with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.2⟩
  | some next => exact ⟨fun eq => by cases eq; exact ⟨rfl,rfl⟩,
      fun ⟨same,eq⟩ => by cases same; cases eq; rfl⟩

def advance : Cursor → Code α (Option Text × Cursor)
  | .active _ (x::xs) => .done (some x,.active false xs)
  | .active _ [] => (Plan.send missing).bind fun _ => .done (none,.completed)
  | .completed => .done (none,.completed)

theorem advance_iff {cursor next : Cursor} {yielded : Option Text} :
    Runs (plain (serve host)) (advance cursor) (g,s) (yielded,next) (k,t) ↔
      g = k ∧ pull host s cursor = some (yielded,next,t) := by
  cases cursor with
  | active start items =>
    cases items with
    | nil =>
      rw [advance,Runs.bind_iff,pull]
      constructor
      · rintro ⟨_,⟨u,v⟩,sent,h⟩
        obtain ⟨same,dispatched⟩ := send_iff.mp sent
        obtain ⟨eq,last⟩ := Runs.done_iff.mp h
        cases last; cases same; cases eq
        rw [dispatched]
        exact ⟨rfl,rfl⟩
      · rintro ⟨same,h⟩
        obtain ⟨v,sent,eq⟩ := Objects.Assign.bind_some_iff.mp h
        cases eq; cases same
        exact ⟨(),_,send_iff.mpr ⟨rfl,sent⟩,Runs.done_iff.mpr ⟨rfl,rfl⟩⟩
    | cons x xs =>
      rw [advance,Runs.done_iff,pull]
      constructor
      · rintro ⟨eq,w⟩; cases eq; cases w; exact ⟨rfl,rfl⟩
      · rintro ⟨same,eq⟩; cases same; cases eq; exact ⟨rfl,rfl⟩
  | completed =>
    rw [advance,Runs.done_iff,pull]
    constructor
    · rintro ⟨eq,w⟩; cases eq; cases w; exact ⟨rfl,rfl⟩
    · rintro ⟨same,eq⟩; cases same; cases eq; exact ⟨rfl,rfl⟩

theorem dispatch_iff (start : Bool) :
    Runs (plain (serve host)) (advance (.active start [])) (g,s) (none,.completed) (g,t) ↔
    host missing s = some t := by
  rw [advance_iff,and_iff_right rfl,pull]
  cases host missing s with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some next => exact ⟨fun eq => by cases eq; rfl,fun eq => by cases eq; rfl⟩

end JsProof.JSCert.Registered.DelegatedPull
