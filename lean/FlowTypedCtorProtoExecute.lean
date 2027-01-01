import FlowTypedCtorProtoView
import FlowTypedCtorProtoStart

/-! Read the new target's prototype, then handle the argument's object
semantics only for a normal result. Preserve the exact heap of an abrupt
getter, including the object allocated for its exception. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorProtoComposition
open TypedCtorProto
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Construction (Argument Geometry layout initialized_iff)
open Objects.ConstructorRealm (protoKey)
open Objects.SpeciesConstructor (ctorKey)
open Flow.Linear (Code machine expansion fetch require isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (followed required)
open TypedCtorNewComposition (executeAt executeAt_iff expect expect_iff)
variable {e : Element} {t : Target} {proto : Proto} {a : TypedCtorProto.Input}
  {result : Expected} {p : TypedCtorProto.Program} {withRealm : Bool}
open Flow.ConstructorLookup (finish finish_iff)
open Flow.Effect (Implements)
open Objects.TypedArrays.Construction (Constructs)
variable {id : Nat} {out : Objects.Completion Witness} {h u : World}

def afterRead (a : TypedCtorProto.Input) (e : Element) (id : Nat) :
    Code World (Objects.Completion Witness) :=
  (isolate () (objectReads a)).bind fun _ => finish e (a.arg e) id

theorem afterRead_iff (a : TypedCtorProto.Input) (e : Element) (id : Nat) :
    Implements machine (afterRead a e id) (Objects.TypedArrays.Construction.finish e (a.arg e) id) := by
  intro h out u
  rw [afterRead,Runs.bind_iff,← finish_iff e (a.arg e) id (sys := machine)]
  constructor
  · rintro ⟨⟨⟨⟩,⟨⟩⟩,_,pre,step⟩
    obtain rfl := (isolate_iff.mp pre).2
    exact step
  · intro step
    exact ⟨((),()),_,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (objectReads_ok a),rfl⟩,step⟩

def construct (t : Target) (e : Element) (a : TypedCtorProto.Input) :
    Code World (Objects.Completion Witness) :=
  require ((a.arg e).accepts = true) <|
    Flow.ObjectEffect.next
      (Flow.ConstructorLookup.read (TypedIntrinsic.dispatch calls) t.ops targetId intrinsic)
      (afterRead a e)

theorem construct_iff :
    Trace (construct t e a) h out u ↔
      Constructs t.ops e intrinsic targetId (a.arg e) h (out,u) := by
  have link : Flow.OrdinaryAccess.Dispatches machine (TypedIntrinsic.dispatch calls) t.ops.calls :=
    TypedIntrinsic.dispatches _
  rw [Trace,Flow.VM.execution_iff,construct,Flow.Linear.require_iff,
    Flow.ObjectEffect.chain (Flow.ConstructorLookup.read_iff link targetId intrinsic)
      (afterRead_iff a e),Objects.TypedArrays.Construction.prepared_iff]
  exact and_congr_right fun _ =>
    Objects.Outcome.after_iff (fun _ => Objects.ConstructorRealm.read_iff)
      (fun _ _ => Objects.TypedArrays.Construction.finished_iff)

theorem throws (a : TypedCtorProto.Input) (e : Element) (ready : a.Prepared e) :
    Trace (construct .accessor e a) Target.accessor.world
      (.throwValue (.object (error Target.accessor.world).1)) (error Target.accessor.world).2 :=
  construct_iff.mpr ⟨ready.2.1,.thrown (.thrown failure.1)⟩

theorem thrown_only (ready : a.Prepared e)
    (run : Trace (construct .accessor e a) Target.accessor.world out u) :
    out = .throwValue (.object (error Target.accessor.world).1) ∧
      u = (error Target.accessor.world).2 :=
  Prod.mk.inj (Objects.TypedArrays.Construction.unique (construct_iff.mp run)
    (construct_iff.mp (throws _ _ ready)))

end JsProof.Test262.TypedCtorProtoComposition
