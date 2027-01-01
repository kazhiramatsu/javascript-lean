import FlowTypedCtorProtoExecute

/-! Compare the constructor only when the source requests it, followed
by the prototype. In the throw branch identify the exception constructor
on the heap delivered by the accessor. -/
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
variable {w : Witness} {h : World} {q : Option Bool}

def checkCtorValue (w : Witness) (h : World) : Option Bool → Code Unit Unit
  | none => .done ()
  | some obj =>
    require (TypedArrayIndex.route ctorKey = some .ordinary) <|
      executeAt (TypedIntrinsic.read calls w.id ctorKey 3) h
        (.normal (.object (if obj then objectCtor else localCtor))) h

theorem claim_iff (read : ReadBack w h proto) :
    Trace (checkCtorValue w h q) () () () ↔ CtorClaim proto q := by
  cases q with
  | none => exact ⟨fun _ => trivial,fun _ => .refl⟩
  | some obj =>
    have found := read.2 false Objects.DataViews.zeros
    rw [TypedArrayIndex.ordinary_fetch (TypedArrayIndex.classified_iff.mp rfl)] at found
    rw [checkCtorValue,required,executeAt_iff,Trace,Flow.VM.execution_iff,TypedIntrinsic.read_iff,
      Objects.get_iff,CtorClaim]
    constructor
    · rintro ⟨_,got⟩
      exact Objects.Value.object.inj (Objects.Completion.normal.inj
        (Prod.mk.inj (Option.some.inj (found.symm.trans got))).1)
    · intro ok
      rw [← ok]
      exact ⟨rfl,found⟩

def compare (w : Witness) (h : World) (proto : Proto) (q : Option Bool) : Code Unit Unit :=
  (checkCtorValue w h q).bind fun _ =>
    expect (Objects.Lineage.reflectGet h (.object w.id) = some (.normal (.object proto.id),h))

theorem compare_iff (read : ReadBack w h proto) :
    Trace (compare w h proto q) () () () ↔ CtorClaim proto q := by
  rw [compare,followed,claim_iff read,expect_iff]
  refine ⟨And.left,fun ok => ⟨ok,?_⟩⟩
  exact read.1 ⟨0,fun _ => none,fun s _ _ => s⟩

theorem normal_form (chosen : t.chosen = some proto)
    (run : Trace (construct t e a) t.world (.normal w) h) :
    ∃ g, Objects.TypedArrays.Construction.Initialized e (a.arg e) g ∧
      (.normal w,h) = g.put e proto.id t.world := by
  have valid := construct_iff.mp run
  cases valid.2 with
  | normal access finished =>
    have unique := Option.some.inj ((Objects.ConstructorRealm.read_iff.mpr access).symm.trans
      (Objects.ConstructorRealm.read_iff.mpr (Target.selected chosen)))
    cases unique
    obtain ⟨g,init,_,eq,_⟩ := finished
    exact ⟨g,init,eq⟩

def assertion (t : Target) (result : Expected) :
    Objects.Completion Witness → World → Code Unit Unit
  | .throwValue (.object i),h =>
    match result with
    | .thrown =>
      require (t = .accessor) <|
        executeAt (TypedIntrinsic.read calls i ctorKey 2) h (.normal (.object exceptionCtor)) h
    | _ => .blocked "unexpected exception"
  | .normal w,h =>
    match result with
    | .normal proto q => require (t.chosen = some proto) (compare w h proto q)
    | _ => .blocked "expected exception"
  | _,_ => .blocked "unexpected completion"

def invoke (t : Target) (e : Element) (a : TypedCtorProto.Input) (result : Expected) :
    Code Unit Unit :=
  (isolate t.world (construct t e a)).bind fun out => assertion t result out.1 out.2

theorem invoke_iff (ready : a.Prepared e) :
    Trace (invoke t e a result) () () () ↔ Observed t e (a.arg e) result := by
  rw [invoke,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨⟨status,h⟩,⟨⟩,exec,answer⟩
    have run : Trace (construct t e a) t.world status h :=
      Flow.VM.execution_iff.mpr (isolate_iff.mp exec).1
    dsimp only at answer
    cases status with
    | typeError => cases answer
    | throwValue v =>
      cases v with
      | primitive | symbol => cases answer
      | object i =>
        cases result with
        | normal => cases answer
        | thrown =>
          obtain ⟨rfl,seen⟩ := Flow.Linear.require_iff.mp answer
          obtain ⟨eq,rfl⟩ := thrown_only ready run
          cases eq
          exact .thrown rfl (construct_iff.mp run)
            (TypedIntrinsic.read_iff.mp (Flow.VM.execution_iff.mp
              (executeAt_iff.mp (Flow.VM.execution_iff.mpr seen))))
    | normal w =>
      cases result with
      | thrown => cases answer
      | normal proto q =>
        obtain ⟨chosen,check⟩ := Flow.Linear.require_iff.mp answer
        obtain ⟨g,initialized,equality⟩ := normal_form chosen run
        rw [Geometry.put] at equality
        cases equality
        have found := readBack e t proto g
        exact .made chosen initialized (construct_iff.mp run) found
          ((compare_iff found).mp (Flow.VM.execution_iff.mpr check))
  · intro ok
    cases ok with
    | thrown eq exec found =>
      exact ⟨(_,_),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (construct_iff.mpr exec),rfl⟩,
        Flow.Linear.require_iff.mpr ⟨eq,Flow.VM.execution_iff.mp (executeAt_iff.mpr
          (Flow.VM.execution_iff.mpr (TypedIntrinsic.read_iff.mpr found)))⟩⟩
    | made chosen init exec read claim =>
      exact ⟨(_,_),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (construct_iff.mpr exec),rfl⟩,
        Flow.Linear.require_iff.mpr ⟨chosen,Flow.VM.execution_iff.mp ((compare_iff read).mpr claim)⟩⟩

end JsProof.Test262.TypedCtorProtoComposition
