import FlowClassProbeRead
import Test262ArgumentEscape

/-! Forward a normal Get result only. All accessor calls in this
    projection fail, so a successful read cannot change its heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ArgumentEscape.EscapeFlow
open Objects DescriptorScripts
open Values (Text)
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open ArgumentScripts.MapFlow (Code)

def fire : Flow.OrdinaryAccess.Dispatcher State Empty Empty :=
  fun _ _ _ => .done .typeError

theorem dispatched : Flow.OrdinaryAccess.Dispatches machine fire calls := by
  intro f r args h out t
  rw [Flow.Linear.runs_iff]; rfl

def get (i : ObjectId) (k : Key) : Code V :=
  .read fun h =>
  (Flow.OrdinaryAccess.get fire i k (.object i) h.nodes.length).bind fun
  | .normal x => .done x
  | _ => .blocked "expected normal Get"

theorem got {i k h v t} :
    Runs machine (get i k) h v t ↔ Gets h i k v ∧ h = t := by
  rw [get,Flow.Runs.read_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨out,u,run,done⟩
    have obs := (Flow.OrdinaryAccess.get_iff dispatched ..).mp run
    cases out with
    | normal x =>
      cases done
      dsimp only at obs
      have readback : read h i k = some v := by rw [read,obs]
      have property := read_iff.mp readback
      obtain ⟨_,state⟩ := Prod.mk.inj (Option.some.inj ((Objects.get_iff.mp property).symm.trans obs))
      exact ⟨property,state⟩
    | _ => cases done
  · rintro ⟨property,rfl⟩
    exact ⟨.normal v,h,(Flow.OrdinaryAccess.get_iff dispatched ..).mpr
      (Objects.get_iff.mp property),.done⟩

def reference (i : ObjectId) (k : Key) : Code ObjectId :=
  (get i k).bind fun
  | .object j => .done j
  | _ => .blocked "expected reference"

theorem ref_iff {i k h j t} :
    Runs machine (reference i k) h j t ↔ Gets h i k (.object j) ∧ h = t := by
  rw [reference,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨x,u,read,done⟩
    cases x with
    | object => cases done; exact got.mp read
    | _ => cases done
  · exact fun proof => ⟨_,_,got.mpr proof,.done⟩

def requireWrite (op : Code (Objects.Completion Bool)) : Code Unit :=
  op.bind fun
  | .normal true => .done ()
  | _ => .blocked "rejected object update"

theorem updated {op h t} :
    Runs machine (requireWrite op) h () t ↔ Runs machine op h (.normal true) t := by
  rw [requireWrite,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨(⟨_|_⟩|_|_),_,ran,done⟩ <;> cases done
    exact ran
  · exact fun ran => ⟨_,_,ran,.done⟩

end JsProof.Test262.ArgumentEscape.EscapeFlow
