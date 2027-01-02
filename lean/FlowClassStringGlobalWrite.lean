import FlowClassStringGlobalBinding

/-! Assignment is an ordinary receiver write with one unit of lookup depth. Its target must be a previously declared, uninitialized own data binding. -/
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

def assign (k : Key) (v : V) : Code Unit :=
  .read fun h => fetch (h.node 36) fun o =>
  insist (decide (o.own k = some (varProperty .undef))) <|
    (Flow.OrdinaryAccess.set fire 36 k v (.object 36) 1).bind fun
      | .normal true => .done ()
      | _ => .blocked "global assignment failed"

theorem assign_iff {h k v t} (strict : Bool) :
    Flow.Runs machine (assign k v) h () t ↔ Placed strict h k v t := by
  rw [assign,Flow.Runs.read_iff,fetching]
  constructor
  · rintro ⟨o,found,step⟩
    obtain ⟨ok,rest⟩ := insisting.mp step
    obtain ⟨out,u,did,done⟩ := Flow.Runs.bind_iff.mp rest
    rcases out with (_|_)|_|_ <;> cases done
    have own := of_decide_eq_true ok
    have run := (Flow.OrdinaryAccess.set_iff fires ..).mp did
    have eq := Option.some.inj (run.symm.trans
      (Objects.set_iff.mp (own_operations getter found .undef own v).2))
    cases eq
    apply placed _ strict
    refine Assign.bind_some_iff.mpr ⟨o,found,?_⟩
    rw [guard,ite_eq_left own]
    rfl
  rintro ⟨o,next,found,own,_,set,_⟩
  exact ⟨o,found,insisting.mpr ⟨decide_eq_true own,
    .bind ((Flow.OrdinaryAccess.set_iff fires ..).mpr (Objects.set_iff.mp set)) .done⟩⟩

theorem place_iff {h k v t} (strict : Bool) :
    place h k v = some t ↔ Placed strict h k v t := by
  refine ⟨fun ok => placed ok strict,?_⟩
  rintro ⟨o,_,found,own,_,set,_⟩
  have eq := Option.some.inj ((Objects.set_iff.mp set).symm.trans
    (Objects.set_iff.mp (own_operations getter found .undef own v).2))
  cases eq
  refine Assign.bind_some_iff.mpr ⟨o,found,?_⟩
  rw [guard,ite_eq_left own]
  rfl

end JsProof.Test262.StringGlobal.GlobalFlow
