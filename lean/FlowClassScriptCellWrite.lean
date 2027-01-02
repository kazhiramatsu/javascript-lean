import FlowClassScriptCellUpdate
import ObjectGlobalFunction

/-! Write an already initialized script var. A pre-existing accessor or
    a property with incompatible attributes cannot satisfy this step. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ScriptCell
open Objects
open Objects.TopLevel (varProperty own_operations)
open Linear (Code effect sequence machine fetch insist)
variable {S : Type} {i j fn : ObjectId} {h t : Heap S} {k : Key}
variable {fire : OrdinaryAccess.Dispatcher S Empty Empty} {call : Calls S}

variable {old v : Objects.Value}

def reassign (fire : OrdinaryAccess.Dispatcher S Empty Empty)
    (i : ObjectId) (k : Key) (old v : Objects.Value) : Code (Heap S) Unit :=
  .read fun h => fetch (h.node i) fun o =>
    if o.own k = some (varProperty old) then
      (OrdinaryAccess.set fire i k v (.object i) 1).bind fun
      | .normal true => .done ()
      | _ => .blocked "script variable was not initialized"
    else .blocked "not the current script var"

theorem reassigned (models : OrdinaryAccess.Dispatches machine fire call) :
    Runs machine (reassign fire i k old v) h () t ↔ GlobalVar.write i h k old v = some t := by
  rw [reassign,Runs.read_iff,GlobalVar.write]
  cases node : h.node i with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
  | some o =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    by_cases slot : o.own k = some (varProperty old)
    · rw [ite_eq_left slot]
      simp only [guard,slot,ite_true,Option.bind_some,pure]
      have hit := Objects.set_iff.mp (own_operations call node _ slot v).2
      constructor
      · intro ok
        obtain ⟨b,u,step,done⟩ := Runs.bind_iff.mp ok
        cases Option.some.inj (hit.symm.trans ((OrdinaryAccess.set_iff models i k v (.object i) 1).mp step))
        cases done
        rfl
      intro eq
      cases eq
      exact .bind ((OrdinaryAccess.set_iff models i k v (.object i) 1).mpr hit) .done
    rw [ite_eq_right slot]
    simp only [guard,slot,ite_false]
    exact ⟨fun no => (by cases no),fun no => (by cases no)⟩



theorem assigned (models : OrdinaryAccess.Dispatches machine fire call) (strict : Bool) :
    Runs machine (reassign fire i k old v) h () t ↔ GlobalVar.Assigned i call strict h k old v t := by
  rw [reassigned models]
  refine ⟨fun ok => GlobalVar.assigned call ok strict,?_⟩
  rintro ⟨o,_,node,slot,_,write,_⟩
  have hit := Objects.set_iff.mp (own_operations call node _ slot v).2
  cases congrArg Prod.snd (Option.some.inj (hit.symm.trans (Objects.set_iff.mp write)))
  rw [GlobalVar.write,node]
  simp only [Option.bind_eq_bind,Option.bind_some,guard,slot,ite_true]
  rfl

end JsProof.Flow.ScriptCell
