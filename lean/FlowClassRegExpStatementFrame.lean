import FlowClassRegExpStatementProgram

/-! Intrinsic availability is stable across fresh function and class bindings.
    No claim about canonical identities follows from Pair alone. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpStatement.StatementFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch isolate)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V allocate fire fires)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open StringFlags (Realm)
open RegExpModifier (initial createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff)
open RegExpContext.ContextFlow (heapCell Plan)
open Flow.Linear (Cell)
open ReturnFlowComposition (follow follow_eq)

def Accessible (h : World) : Prop :=
  ∃ o, h.node StringMatchIterator.ctor = some o ∧
    o.own RegExpConstructor.protoKey = some (.data (.object StringFlags.prototype) false false false)

theorem entry : Accessible initial.heap :=
  ⟨(initial.heap.node StringMatchIterator.ctor).getD {},rfl,rfl⟩

theorem prior_frame {h t x} (ok : Runs machine (setup x) h () t) (ne : j ≠ globalId)
    (node : h.node j = some o) : (state t x).node j = some o := by
  have old := setup_frame ok ne node
  cases x with
  | classDecl name => exact (linked t name false).old _ _ old
  | _ => exact old

theorem constructor_read {h t x} (known : Accessible h)
    (ok : Runs machine (setup x) h () t) : RegExpModifier.proto.check (state t x) = true := by
  obtain ⟨_,node,slot⟩ := known
  have read := prior_frame ok (by decide : StringMatchIterator.ctor ≠ globalId) node
  exact RegExpMatch.AccessFlow.checked.mpr ⟨_,.own (n := 2) read slot,.data⟩

theorem ready {p : Program} {a : Realm} {out}
    (success : createRx a p.literal = some out) (b : World)
    (available : RegExpModifier.proto.check b = true) :
    ∃ raw, createRx ⟨b,{}⟩ p.literal = some raw := by
  rw [createRx] at success
  split at success
  next valid =>
    obtain ⟨pat,compiled,_⟩ := Assign.bind_some_iff.mp success
    have size := (Bool.and_eq_true_iff.mp valid).2
    have usable : RegExpModifier.canEnter b p.literal = true :=
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,available⟩,size⟩
    rw [createRx,ite_eq_left usable,compiled]
    exact ⟨_,rfl⟩
  next => cases success

end JsProof.Test262.RegExpStatement.StatementFlow
