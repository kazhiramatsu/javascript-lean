import FlowTypedCtorNewSource
import FlowClassOrdinarySet

/-! Target setup is a heap transition. The argument plan establishes
the primitive checks and allocates nested arrays before constructing.
An empty record's properties are inspected in the successful branch of
prototype resolution, never on the throwing path. -/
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
open TypedCtorNewComposition (index index_iff nested nested_iff property property_iff)
open GeneratorMeta (key)

def install : Target → Code World Unit
  | .accessor =>
    .read fun h =>
      fetch (h.node targetId) fun obj =>
      require (obj.own protoKey = none) <|
      fetch (Objects.Properties.define obj protoKey {getter := some (some getterId)}) fun out =>
      .write (h.setNode targetId out) (.done ())
  | which =>
    (Flow.OrdinaryAccess.set (TypedIntrinsic.dispatch calls) targetId protoKey
      which.replacement (.object targetId) 1).bind fun out =>
    require (out = .normal true) (.done ())

theorem install_iff : Trace (install t) t.before () t.world ↔ t.Setup := by
  have via (which : Target) :
      Trace ((Flow.OrdinaryAccess.set (TypedIntrinsic.dispatch calls) targetId protoKey
        which.replacement (.object targetId) 1).bind fun out =>
        require (out = .normal true) (.done ())) which.before () which.world ↔
      Objects.Set calls which.before targetId protoKey which.replacement (.object targetId) 1
        (.normal true,which.world) := by
    rw [Trace,Flow.VM.execution_iff,Runs.bind_iff,Objects.set_iff]
    constructor
    · rintro ⟨_,_,move,asserted⟩
      obtain ⟨rfl,done⟩ := Flow.Linear.require_iff.mp asserted
      cases done
      exact (Flow.OrdinaryAccess.set_iff (TypedIntrinsic.dispatches calls) _ _ _ _ _).mp move
    · intro step
      exact ⟨.normal true,_,(Flow.OrdinaryAccess.set_iff (TypedIntrinsic.dispatches calls) _ _ _ _ _).mpr
        step,Flow.Linear.require_iff.mpr ⟨rfl,.done⟩⟩
  cases t with
  | accessor =>
    constructor
    · exact fun _ => Target.setup _
    · rintro ⟨node,missing,define,world⟩
      rw [Trace,Flow.VM.execution_iff,install,Runs.read_iff,Flow.Linear.fetch_runs]
      exact ⟨_,node,Flow.Linear.require_iff.mpr ⟨missing,Flow.Linear.fetch_runs.mpr
        ⟨_,Objects.Properties.define_iff.mpr define,.write (Runs.done_iff.mpr ⟨rfl,world⟩)⟩⟩⟩
  | custom => exact via .custom
  | current => exact via .current
  | remote => exact via .remote

def prepare (e : Element) (a : TypedCtorProto.Input) : Code Unit Unit :=
  require (a.small = true) <|
  match a with
  | .count n | .buffer _ n => index n
  | .concrete src n => (index n).bind fun _ => nested src n
  | .same => nested e 0
  | .emptyList =>
    expect (Objects.Arrays.literal (some 0) [] = some (Objects.Arrays.build (some 0) 0 []))
  | .absent | .emptyObject => .done ()

theorem prepare_iff : Trace (prepare e a) () () () ↔ a.Prepared e := by
  rw [prepare.eq_def,required]
  constructor
  · exact fun h => TypedCtorProto.Input.prepared e h.1
  · intro ok
    refine ⟨ok.1,?_⟩
    cases a with
    | count => exact index_iff.mpr ok.2.1
    | buffer => exact index_iff.mpr ok.2.2
    | concrete => exact followed.mpr ⟨index_iff.mpr ok.2.2.1,nested_iff.mpr ok.2.2.2⟩
    | same => exact nested_iff.mpr ok.2.2
    | emptyList => exact expect_iff.mpr ok.2.2
    | absent | emptyObject => exact .refl

def objectReads : TypedCtorProto.Input → Code Unit Unit
  | .emptyObject =>
    (property EmptyRecord (.symbol 0) .undef).bind fun _ => property EmptyRecord (key "length") .undef
  | _ => .done ()

theorem objectReads_ok (a : TypedCtorProto.Input) : Trace (objectReads a) () () () := by
  cases a with
  | emptyObject =>
    have ready := TypedCtorProto.Input.prepared (x := .emptyObject) .int8 rfl
    exact followed.mpr ⟨property_iff.mpr ready.2.2.1,property_iff.mpr ready.2.2.2⟩
  | _ => exact .refl

end JsProof.Test262.TypedCtorProtoComposition
