import FlowClassRegExpCollect

/-! The global path resets lastIndex before the first request even if its current value is zero. A rejected write prevents the first request. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ReplacementSchedule
open Objects
open Values (Text)
open ObjectEffect (Code next)
open Effect (Implements)
open PatternProtocol (Models Methods)
open RegExpReplace (Capture Captures Material)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : RegExpExec.Ops S}
open RegExpExec (Request)
open OrdinaryAccess (Dispatcher Dispatches)
variable {set : Dispatcher S Q R}

open RegExpReplace (Results)

theorem loop_iff (ok : Models sys m ops) (store : Dispatches sys set ops.setter) (q fuel) :
    Implements sys (collectResults m set ops q fuel []) (RegExpReplace.loop ops q fuel) := by
  intro h result t
  rw [results_iff ok store,RegExpReplace.loop_iff]
  refine ⟨fun ⟨y,steps,eq⟩ => ⟨_,y,steps,Prod.ext rfl eq⟩,?_⟩
  rintro ⟨_,y,steps,eq⟩
  cases eq
  exact ⟨y,steps,rfl⟩

def scan (m : Methods S Q R) (set : Dispatcher S Q R) (ops : RegExpExec.Ops S)
    (q : Request) (fuel : Nat) : Code S Q R Results :=
  if q.global then next (write set ops q.receiver RegExpQuery.zero ()) fun _ =>
    collectResults m set ops q fuel []
  else collectResults m set ops q fuel []

theorem scan_iff (ok : Models sys m ops) (store : Dispatches sys set ops.setter) (q fuel) :
    Implements sys (scan m set ops q fuel) (RegExpReplace.scan ops q fuel) := by
  intro h out t
  rw [scan,RegExpReplace.scan]
  cases q.global with
  | false => exact loop_iff ok store q fuel
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact proceed (write_iff store q.receiver RegExpQuery.zero ())
      (g := fun _ => RegExpReplace.loop ops q fuel) (fun _ => loop_iff ok store q fuel)

theorem scanned (ok : Models sys m ops) (store : Dispatches sys set ops.setter)
    {h q n out t} :
    Runs sys (scan m set ops q n) h out t ↔ RegExpReplace.Scanned ops q n h (out,t) :=
  (scan_iff ok store q n).trans RegExpReplace.scan_iff

end JsProof.Flow.ReplacementSchedule
