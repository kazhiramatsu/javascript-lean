import FlowFunctionNewReceiver
import FlowClassApplyProperty
import FlowClassLinearClosed
import FlowDescriptorsVerify
import FlowClassRemove

/-!
Install a getter and setter on the selected intrinsic before making
the function. The descriptor verifier operates on the actual post-read
heap. Its writes, restoration and deletion keep their own final state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNewComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Calls Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionNew (Form Store Reading Mode string)
variable {S : Type} {h t u : Heap S} {call : Calls S} {i j : ObjectId}
  {x y : V} {mode : Mode} {p : FunctionNew.Program}
open FunctionNew (start prepared born factory)
open FunctionNew.Run (typeName present)
open EvalBaseComposition (construct construct_iff)
open FunctionNew.Accessor (State Where Memory withBoth expect fields ready afterProbe final)
variable {hooks : Calls State} {where_ : Where}

def base := FunctionNew.base ({} : State)

def setup : Code Memory Unit :=
  (ordinary "getFunc" 0).bind fun _ =>
    (modify fun h => DescriptorScripts.bindName h "data" (str "data")).bind fun _ =>
      (ordinary "setFunc" 1).bind fun _ => .done ()

def prepare (pos : Where) : Code Memory ObjectId :=
  setup.bind fun _ =>
    (Descriptors.ApplyFlow.commit .object pos.intrinsic pos.whereKey fields).bind fun
    | .normal _ => ordinary "fun" 0
    | _ => .blocked "accessor definition failed"

theorem setup_eq : store setup base = some withBoth := rfl

theorem prepared_probe (pos) : Trace (prepare pos) base 9 (ready pos) := by
  rw [Trace,trace_iff,prepare,resume,setup_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,Descriptors.ApplyFlow.commit_effect,(FunctionNew.Accessor.installs pos).1]
  cases pos <;> rfl

def probe (pos : Where) : Code Memory Reading :=
  .read fun h => fetch (h.node pos.target) fun obj => fetch (obj.own pos.whereKey) fun
  | d@(.data _ w e c) =>
    (closed (Descriptors.present pos.target pos.whereKey d (expect w e c) false)).bind fun _ =>
      .done (.attributes w e c)
  | _ => .blocked "expected a data descriptor"

theorem probe_eq (pos h) : effect (probe pos) h = FunctionNew.Run.attr pos h := by
  have tested (d desc) :
      effect (closed (Descriptors.present pos.target pos.whereKey d desc false)) h =
        (DescriptorScripts.verifyPresent h pos.target pos.whereKey d desc false).map (Prod.mk ()) :=
    saved_eq h fun _ => (closed_iff (sys:=Descriptors.isolated)).trans (Descriptors.present_matches ..)
  rw [probe,effect,FunctionNew.Run.attr,FunctionNew.Accessor.own]
  cases h.node pos.target with
  | none => rfl
  | some o =>
    dsimp only [fetch,Bind.bind,Option.bind]
    cases o.own pos.whereKey with
    | none => rfl
    | some d =>
      cases d with
      | accessor => rfl
      | data v w e c =>
        dsimp only [fetch]
        rw [sequence,tested]
        cases DescriptorScripts.verifyPresent h pos.target pos.whereKey (.data v w e c)
            (expect w e c) false <;> rfl

theorem probed (pos) :
    Trace (probe pos) (ready pos) (FunctionNew.requested pos).asReading (afterProbe pos) := by
  rw [Trace,trace_iff,probe_eq,FunctionNew.Run.attr,(FunctionNew.Accessor.installs pos).2.2.2.1]
  exact GeneratorMeta.repack (rfl : some pos.old = some pos.old)
    (GeneratorMeta.repack (FunctionNew.Accessor.probe pos).2.2.1 rfl)

theorem shadow (pos : Where) (hooks : Calls State) :
    Trace (read hooks 9 (key "prototype") 1) (ready pos) (.object 8) (ready pos) ∧
    Trace (read hooks pos.target pos.whereKey 1) (ready pos) (.object pos.field) (ready pos) ∧
    Trace (read hooks 8 (.symbol 1) 2) (ready pos) .undef (ready pos) := by
  obtain ⟨p,d,tag,_⟩ := FunctionNew.Accessor.shadow pos hooks .undef
  exact ⟨read_iff.mpr p,read_iff.mpr d,read_iff.mpr tag⟩

end JsProof.Test262.FunctionNewComposition
