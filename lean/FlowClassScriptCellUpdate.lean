import FlowClassScriptCell

/-! Initialize an own cell using ordinary [[Set]] with the global object
    as the receiver. No inherited getter or setter can be selected here. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ScriptCell
open Objects
open Objects.TopLevel (varProperty globalWrite declare_script own_operations)
open Linear (Code effect fetch insist machine)
variable {S : Type} {i : ObjectId} {h t : Heap S} {k : Key} {v : Objects.Value}

variable {fire : OrdinaryAccess.Dispatcher S Empty Empty} {call : Calls S}

def install (fire : OrdinaryAccess.Dispatcher S Empty Empty)
    (i : ObjectId) (k : Key) (v : Objects.Value) : Code (Heap S) Unit :=
  .read fun h => fetch (h.node i) fun o =>
    if o.own k = some (varProperty .undef) then
      (OrdinaryAccess.set fire i k v (.object i) 1).bind fun
      | .normal true => .done ()
      | _ => .blocked "script variable was not initialized"
    else .blocked "not an uninitialized script var"

theorem installed (models : OrdinaryAccess.Dispatches machine fire call) :
    Runs machine (install fire i k v) h () t ↔ GlobalVar.place i h k v = some t := by
  rw [install,Runs.read_iff,GlobalVar.place]
  cases node : h.node i with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
  | some o =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    by_cases slot : o.own k = some (varProperty .undef)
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

theorem placed (models : OrdinaryAccess.Dispatches machine fire call) (strict : Bool) :
    Runs machine (install fire i k v) h () t ↔ GlobalVar.Placed i call strict h k v t := by
  rw [installed models]
  refine ⟨fun ok => GlobalVar.placed call ok strict,?_⟩
  rintro ⟨o,_,node,slot,_,write,_⟩
  have hit := Objects.set_iff.mp (own_operations call node _ slot v).2
  cases congrArg Prod.snd (Option.some.inj (hit.symm.trans (Objects.set_iff.mp write)))
  rw [GlobalVar.place,node]
  simp only [Option.bind_eq_bind,Option.bind_some,guard,slot,ite_true]
  rfl

end JsProof.Flow.ScriptCell
