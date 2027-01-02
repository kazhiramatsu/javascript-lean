import FlowClassStringPoisonObject

/-! Resolve the binding before initializing the replacement object.
    Run a setter, if present, with the original receiver and the registry
    including the just-evaluated descriptors. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPoison.PoisonFlow
open Objects
open Values (Text)
open Flow.Linear (effect sequence machine fetch expectTrue Confirms)
open StringScripts (State World Expected proto)
open StringScripts.StringFlow (Code OutcomeCode V allocate)
open StringFlags.FlagFlow (definePlan define_plan_iff allocation expect expect_iff)
open RegExpClosures.ClosureFlow (fetch_iff)

def change (i : ObjectId) (xs : Entries) : ProgramCode Unit :=
  (loadPlan (.ordinary xs)).bind fun j => .read fun t => heap.embed <|
    (Flow.OrdinaryAccess.set (StringFlags.FlagFlow.handler t.realm.scope) i
      Strings.Protocol.flags (.object j) (.object i) 3).bind fun
      | .normal true => .done ()
      | _ => .blocked "failed assignment to flags"

theorem overwrite_iff {s i xs u} :
    Flow.Runs machine (change i xs) s () u ↔ Overwritten s i xs u := by
  rw [change,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨j,t,made,next⟩
    obtain ⟨h,ran,eq⟩ := heap.frame.mp (Flow.Runs.read_iff.mp next)
    obtain ⟨out,_,set,done⟩ := Flow.Runs.bind_iff.mp ran
    rcases out with (_|_)|_|_ <;> cases done
    exact ⟨j,t,h,load_iff.mp made,Objects.set_iff.mpr
      ((Flow.OrdinaryAccess.set_iff (StringFlags.FlagFlow.handles _) ..).mp set),eq.symm⟩
  rintro ⟨j,t,h,made,set,rfl⟩
  refine ⟨_,_,load_iff.mpr made,Flow.Runs.read_iff.mpr
    (heap.frame.mpr ⟨h,Flow.Runs.bind_iff.mpr ⟨.normal true,h,?_,.done⟩,rfl⟩)⟩
  exact (Flow.OrdinaryAccess.set_iff (StringFlags.FlagFlow.handles _) ..).mpr (Objects.set_iff.mp set)

end JsProof.Test262.StringPoison.PoisonFlow
