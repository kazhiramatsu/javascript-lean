import FlowClassPrivateEvalOpen
import FlowClassFreshReference

/-! Read the returned primitive or a public property in the state left by
    the private operation. In particular, a setter runs before read-back. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.PrivateEval.DirectFlow
open Values Objects FreshFlow
open Flow (Runs)

def observe (id : ObjectId) (returned : Fresh.V) : Option String → FreshFlow.Task Datum
  | none => choose (asDatum returned) .done
  | some key =>
    (member id key).bind fun value => choose (asDatum value) .done

variable {s t : Fresh.World} {value : Datum} {key : Option String}

theorem datum_iff {v} :
    Runs machine (choose (asDatum v) .done) s value t ↔ asDatum v = some value ∧ s = t := by
  rw [choose_iff]
  constructor
  · rintro ⟨_,eq,ran⟩
    cases ran
    exact ⟨eq,rfl⟩
  · rintro ⟨eq,rfl⟩
    exact ⟨_,eq,.done⟩

theorem observe_iff {id returned} :
    Runs machine (observe id returned key) s value t ↔
      PrivateEval.observe s id returned key = some value ∧ s = t := by
  cases key with
  | none => exact datum_iff
  | some k =>
    rw [observe,member_bind,PrivateEval.observe]
    constructor
    · rintro ⟨_,got,ran⟩
      rw [got]
      exact datum_iff.mp ran
    · rintro ⟨ok,rfl⟩
      obtain ⟨_,got,last⟩ := PrivateEval.splitBind ok
      exact ⟨_,got,datum_iff.mpr ⟨last,rfl⟩⟩

def result (a : Activation) (field : Option String) : FreshFlow.Task Datum :=
  (run a).bind fun
    | .normal v => observe a.receiver v field
    | _ => .blocked "unexpected private-access exception"

theorem result_iff {a} :
    Runs machine (result a key) s value t ↔ Checked a s key value t := by
  rw [result,Runs.bind_iff]
  constructor
  · rintro ⟨out,_,first,last⟩
    cases out with
    | normal =>
      obtain ⟨ok,rfl⟩ := observe_iff.mp last
      exact ⟨_,run_iff.mp first,ok⟩
    | _ => cases last
  · rintro ⟨_,ran,ok⟩
    exact ⟨_,_,run_iff.mpr ran,observe_iff.mpr ⟨ok,rfl⟩⟩

theorem read_after {a name}
    (ok : Runs machine (result a (some name)) s value t) :
    Fresh.getValue t a.receiver name = some (.primitive value) := by
  obtain ⟨_,_,observed⟩ := result_iff.mp ok
  exact read_back observed

end JsProof.Test262.Classes.PrivateEval.DirectFlow
