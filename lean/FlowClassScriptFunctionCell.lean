import FlowClassScriptCellWrite

/-! CreateGlobalFunctionBinding for an absent own key on an extensible
    target. Define the object property, then set it with the same receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ScriptCell
open Objects
open Objects.TopLevel (varProperty own_operations)
open Linear (Code effect sequence machine fetch insist)
variable {S : Type} {i j fn : ObjectId} {h t : Heap S} {k : Key}
variable {fire : OrdinaryAccess.Dispatcher S Empty Empty} {call : Calls S}

def defineFunction (i : ObjectId) (k : Key) (fn : ObjectId) : Code (Heap S) Unit :=
  .read fun h => fetch (h.node i) fun o =>
    if o.own k = none ∧ o.extensible = true then
      fetch (Properties.validate o.extensible (o.own k) (.full (varProperty (.object fn)))) fun d =>
        .write (h.setNode i (Properties.install o k d)) (.done ())
    else .blocked "expected a fresh function binding"

theorem defined :
    Runs machine (defineFunction i k fn) h () t ↔
      ∃ o u, h.node i = some o ∧ o.own k = none ∧ o.extensible = true ∧
        Properties.Applied o k (.full (varProperty (.object fn))) u ∧ t = h.setNode i u := by
  rw [defineFunction,Runs.read_iff]
  constructor
  · intro ran
    cases hit : h.node i with
    | none => rw [hit,fetch] at ran; cases ran
    | some o =>
      rw [hit,fetch] at ran
      split at ran
      next fresh =>
        cases ok : Properties.validate o.extensible (o.own k) (.full (varProperty (.object fn))) with
        | none => rw [ok,fetch] at ran; cases ran
        | some d =>
          rw [ok,fetch] at ran
          cases Runs.write_iff.mp ran
          exact ⟨o,_,rfl,fresh.1,fresh.2,⟨d,Properties.validate_iff.mp ok,rfl⟩,rfl⟩
      next => cases ran
  rintro ⟨o,_,hit,slot,ext,⟨_,valid,rfl⟩,rfl⟩
  rw [hit,fetch,ite_eq_left ⟨slot,ext⟩,Properties.validate_iff.mpr valid,fetch]
  exact .write .done

def declareFunction (fire : OrdinaryAccess.Dispatcher S Empty Empty)
    (i : ObjectId) (k : Key) (fn : ObjectId) : Code (Heap S) Unit :=
  (defineFunction i k fn).bind fun _ => reassign fire i k (.object fn) (.object fn)

theorem function_iff (models : OrdinaryAccess.Dispatches machine fire call) :
    Runs machine (declareFunction fire i k fn) h () t ↔ GlobalVar.bindFunction i h k fn = some t := by
  rw [declareFunction,Runs.bind_iff,GlobalVar.bindFunction]
  constructor
  · rintro ⟨_,_,introed,done⟩
    obtain ⟨o,u,hit,slot,ext,valid,rfl⟩ := defined.mp introed
    rw [hit]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ite_eq_left ⟨slot,ext⟩,Properties.define_iff.mpr valid]
    exact (reassigned models).mp done
  intro ok
  obtain ⟨o,hit,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next fresh =>
    obtain ⟨_,valid,done⟩ := Assign.bind_some_iff.mp rest
    exact ⟨_,_,defined.mpr ⟨_,_,hit,fresh.1,fresh.2,Properties.define_iff.mp valid,rfl⟩,
      (reassigned models).mpr done⟩
  next => cases rest

theorem bound (models : OrdinaryAccess.Dispatches machine fire call) :
    Runs machine (declareFunction fire i k fn) h () t ↔ GlobalVar.FunctionBound i call h k fn t := by
  refine ⟨fun ran => GlobalVar.functionBound call ((function_iff models).mp ran),?_⟩
  rintro ⟨_,_,node,slot,ext,valid,write⟩
  exact .bind (defined.mpr ⟨_,_,node,slot,ext,valid,rfl⟩)
    ((assigned models false).mpr (write false))

end JsProof.Flow.ScriptCell
