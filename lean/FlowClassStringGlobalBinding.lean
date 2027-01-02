import FlowClassStringDeclaration
import FlowClassStringOverrideExact
import Test262StringGlobal

/-! Global var creation checks the own property, ignoring inherited methods. The binding and property operation refer to the same world. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringGlobal.GlobalFlow
open Objects
open Objects.TopLevel
open Flow.Linear (machine fetch fetching insist insisting)
open StringScripts (World getter)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open StringOverride.OverrideFlow (allocate allocation_iff methods models)

def bindVar (k : Key) : Code Unit :=
  .read fun h => fetch (h.node 36) fun o =>
    insist ((o.own k).isNone && o.extensible) <|
    .write (h.setNode 36 (o.put k (varProperty .undef))) (.done ())

theorem bind_iff {h k t} :
    Flow.Runs machine (bindVar k) h () t ↔ introduce h k = some t := by
  rw [bindVar,Flow.Runs.read_iff,fetching,introduce,Option.bind_eq_bind,Assign.bind_some_iff]
  constructor
  · rintro ⟨o,read,step⟩
    obtain ⟨own,wrote⟩ := insisting.mp step
    rw [Flow.Runs.write_iff] at wrote
    cases wrote
    refine ⟨o,read,?_⟩
    rw [guard,ite_eq_left own]
    rfl
  rintro ⟨o,read,rest⟩
  refine ⟨o,read,insisting.mpr ?_⟩
  cases own : ((o.own k).isNone && o.extensible) <;> rw [own] at rest <;> cases rest
  exact ⟨rfl,.write .done⟩

theorem introduce_iff {h k t} (strict : Bool) :
    introduce h k = some t ↔ Introduced strict h k t := by
  refine ⟨fun run => introduced run strict,?_⟩
  rintro ⟨o,next,found,empty,ext,decl,rfl,_⟩
  cases Option.some.inj (decl.symm.trans (declare_script rfl empty ext strict))
  rw [introduce,found]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [empty,ext]
  rfl

end JsProof.Test262.StringGlobal.GlobalFlow
