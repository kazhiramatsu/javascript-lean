import FlowClassEditWalk

/-! Join normal prefixes on the exact boundary heap. In the abrupt
    case expose the failing instruction and the heap it returned. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.EditSchedule
open Objects
open Objects.ArrayEdit (Action Ops)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

open Objects.ArrayEdit (Trace)

theorem append (ok : Models sys m ops) {h t xs ys tr}
    (left : Runs sys (walk m xs) h ⟨.normal (),t,xs⟩ t)
    (right : Runs sys (walk m ys) t tr tr.heap) :
    Runs sys (walk m (xs ++ ys)) h {tr with actions := xs ++ tr.actions} tr.heap :=
  forward ok ((back ok left).1.append (back ok right).1)

theorem committed (ok : Models sys m ops) {h xs tr t}
    (ran : Runs sys (walk m xs) h tr t) (failed : tr.result ≠ .normal ()) :
    ∃ before a after u, xs = before ++ a :: after ∧ tr.actions = before ++ [a] ∧
      Runs sys (walk m before) h ⟨.normal (),u,before⟩ u ∧
      Runs sys (action m a) u tr.result t := by
  obtain ⟨steps,rfl⟩ := back ok ran
  obtain ⟨before,a,after,u,rfl,seen,prefixRun,stop⟩ := steps.committed failed
  exact ⟨before,a,after,u,rfl,seen,forward ok prefixRun,(action_iff ok a).mpr stop⟩

theorem failure (ok : Models sys m ops) {h u xs a status t}
    (prefixRun : Runs sys (walk m xs) h ⟨.normal (),u,xs⟩ u)
    (stop : Runs sys (action m a) u status t)
    (abrupt : status ≠ .normal ()) (rest : List Action) :
    Runs sys (walk m (xs ++ a :: rest)) h ⟨status,t,xs ++ [a]⟩ t := by
  apply append (tr := ⟨status,t,[a]⟩) ok prefixRun
  rw [walk]
  cases status with
  | normal token => cases token; exact False.elim (abrupt rfl)
  | throwValue | typeError => exact Runs.bind stop (.read .done)

def finish (m : Methods S Q R) (p : ArrayUpdate.Plan) : Code S Q R Objects.Value :=
  (walk m p.script).bind fun tr => .done (tr.result.map fun _ => p.answer)

theorem finish_iff (ok : Models sys m ops) (p) :
    Implements sys (finish m p) (fun h =>
      (ArrayEdit.perform ops h p.script).map (ArrayUpdate.outcome p)) := by
  intro h result t
  dsimp only
  rw [finish,Runs.bind_iff]
  constructor
  · rintro ⟨tr,u,steps,done⟩
    cases done
    obtain ⟨proof,rfl⟩ := back ok steps
    rw [proof.result]
    rfl
  · intro seen
    obtain ⟨tr,used,eq⟩ := Assign.map_some seen
    cases eq
    exact ⟨_,_,forward ok (ArrayEdit.perform_iff.mp used),.done⟩

end JsProof.Flow.EditSchedule
