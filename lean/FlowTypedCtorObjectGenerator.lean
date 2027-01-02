import FlowTypedCtorObjectPut
import FlowGeneratorControlPlan
import FlowClassOrdinarySet

/-! Instantiate the generator machine at the source iterator. A later
next(undefined) invokes the previous suspension with its actual new heap.
Array-like inputs install null as the iterator method by ordinary Set. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorObjectComposition
open TypedCtorObject
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.ObjectInput (shared)
open TypedInput (request)
open TypedInputCells (Place)
open TypedStaticGate.Id (typed)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine expansion effect fetch sequence isolate isolate_iff)
open Flow (Runs)
open GeneratorMeta (V)
variable {p : TypedCtorObject.Program} {s : Source} {e : Element}
  {z : End TypedCtorObject.State} {a : Place} {h t : Memory} {i target : Nat} {v : V}
open GeneratorControlComposition (Segment Fits)
open TypedStaticGate.Id (src next)
open TypedIntrinsic (dispatch dispatches)
open Values (Datum)
abbrev Body := GeneratorControl.Flow Unit
abbrev Receipt := GeneratorControl.Receipt Unit Memory

def localHeap : Flow.Linear.Projection Memory Memory :=
  Flow.Linear.projection id (fun _ h => h) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ _ => rfl)

def noRequest (_ : Unit) : Code Memory V := .blocked "unexpected generator effect"

theorem fits : Fits host noRequest := fun _ _ => rfl

theorem segment_iff {body : Body} {result : Receipt} :
    Segment localHeap noRequest body h result ↔
      GeneratorControl.drive host body h = some result :=
  fits.segment.trans ⟨GeneratorControl.Trace.run,GeneratorControl.drive_sound⟩

def reply (r : Receipt) : Option (Objects.Outcome TypedCtorObject.State V) :=
  let t := r.state
  match r.outcome with
  | .suspended v k => some (answer {t with extra:={t.extra with body:=some (k again)}} (some v))
  | .stopped .normal => some (answer {t with extra:={t.extra with body:=none}} none)
  | _ => none

theorem generator_iff {out : Objects.Outcome TypedCtorObject.State V} :
    generator h = some out ↔ ∃ body result,
      h.extra.body = some body ∧ Segment localHeap noRequest body h result ∧ reply result = some out := by
  constructor
  · intro run
    obtain ⟨body,installed,nextStep⟩ := GeneratorMeta.unpack run
    obtain ⟨result,ran,done⟩ := GeneratorMeta.unpack nextStep
    exact ⟨body,result,installed,segment_iff.mpr ran,done⟩
  · rintro ⟨body,result,installed,ran,done⟩
    exact Objects.Assign.bind_some_iff.mpr ⟨_,installed,Objects.Assign.bind_some_iff.mpr
      ⟨_,segment_iff.mp ran,done⟩⟩

theorem next_iff {big : Bool} {x y : Datum} {out : Objects.Outcome TypedCtorObject.State V} :
    attempt (.generator big x y) next (.object src) [] h = some out ↔
      ∃ body result, h.extra.body = some body ∧
        Segment localHeap noRequest body h result ∧ reply result = some out := by
  exact generator_iff

def Suspensions (x y : Datum) :=
  ∀ h, ∃ a b, Segment localHeap noRequest (twoYields x y) h ⟨.suspended (.primitive x) a,h,[]⟩ ∧
    (∀ u, Segment localHeap noRequest (a again) u ⟨.suspended (.primitive y) b,u,[]⟩) ∧
    ∀ t, Segment localHeap noRequest (b again) t ⟨.stopped .normal,t,[]⟩

theorem suspends (x y : Datum) : Suspensions x y := by
  intro h
  obtain ⟨a,b,first,second,last⟩ := yielded x y h
  exact ⟨a,b,fits.segment.mpr first,fun u => fits.segment.mpr (second u),
    fun t => fits.segment.mpr (last t)⟩

def Setup : Source → Prop
  | .generator big x y =>
    (initial (.generator big x y)).extra.body = some (twoYields x y) ∧ Suspensions x y
  | .arrayLike x y =>
    let h := base (pair x y) {}
    ∀ fn : Objects.Calls TypedCtorObject.State, Flow.VM.Trace expansion
      (Flow.VM.start (Flow.OrdinaryAccess.set (dispatch fn) src TypedStaticGate.iteratorKey
        (.primitive .null) (.object src) h.nodes.length) h)
      (Flow.VM.start (.done (.normal true)) (initial (.arrayLike x y)))
  | _ => True

theorem setup (s : Source) : Setup s := by
  cases s with
  | generator big x y => exact ⟨rfl,suspends x y⟩
  | arrayLike x y =>
    intro fn
    exact Flow.VM.execution_iff.mpr ((Flow.OrdinaryAccess.set_iff (dispatches fn) _ _ _ _ _).mpr
      (Objects.set_iff.mp (null_method x y fn)))
  | _ => exact True.intro

end JsProof.Test262.TypedCtorObjectComposition
