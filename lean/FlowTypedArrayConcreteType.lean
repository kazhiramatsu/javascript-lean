import FlowTypedArrayConcreteGetter

/-! The optional post-assertion getter starts only after a successful
typeof comparison. The failing slot check is recovered from the
result of the inherited getter with the unbranded prototype as this. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayConcreteComposition
open Objects (Calls Heap ObjectId Descriptor)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Field address projection holderNode holder_node)
open TypedArrayBrands (Node Store)
open TypedArrayInstances (Getter initial created)
open TypedArrayChecks (Target)
open TypedArrayConcrete (Throwing proto)
open Flow (Runs)
variable {site : Target} {expected : BuiltinProbe.Expectation} {field : Field}
  {kind other : Element} {fb : Calls Unit}
open Flow.Linear (Code machine expansion effect require require_iff isolate)
open TypedArrayBrands (Observation V)
variable {getter : Getter} {out : Objects.Completion V} {th : Throwing}
variable {name : Values.Text} {probe : Option Throwing}

def expectThrow (fb : Calls Unit) (p : Throwing) : Code Unit Unit :=
  (isolate (projection p.kind .prototype p.getter.key) (get p.kind p.getter fb)).bind
    fun r => require (p.expected = .typeError ∧ r.1 = .typeError) (.done ())

theorem slot_error (g : Getter) (e : g.result.completion = .typeError) :
    g.result = .fail .slot := by
  cases g <;> first | rfl | cases e

theorem throw_iff :
    (∀ fb, Runs machine (expectThrow fb th) () () ()) ↔ Raised th := by
  constructor
  · intro runs
    have one : ∀ fb, th.expected = .typeError ∧
        th.getter.result = .fail .slot ∧
        let h := projection th.kind .prototype th.getter.key
        Flow.VM.Trace expansion (Flow.VM.start (get th.kind th.getter fb) h)
          (Flow.VM.start (.done (.typeError : Objects.Completion V)) h) := by
      intro fb
      obtain ⟨⟨ans,post⟩,_,called,checked⟩ := Runs.bind_iff.mp (runs fb)
      obtain ⟨⟨expected,wrong⟩,_⟩ := require_iff.mp checked
      change ans = .typeError at wrong
      subst ans
      have got := (Flow.Linear.isolate_iff.mp called).1
      have full := (retrieved_iff.mpr (TypedArrayInstances.getter th.kind th.getter)) fb
      obtain ⟨slot,state⟩ := (Flow.VM.execution_iff.mp full).deterministic got
      subst post
      exact ⟨expected,slot_error _ slot,Flow.VM.execution_iff.mpr got⟩
    let fb : Calls Unit := fun _ _ _ h => (.typeError,h)
    exact ⟨(one fb).1,(one fb).2.1,fun any => (one any).2.2⟩
  · rintro ⟨expected,_,access⟩ fb
    exact Runs.bind_iff.mpr ⟨(_,_),_,Flow.Linear.isolate_iff.mpr
      ⟨Flow.VM.execution_iff.mp (access fb),rfl⟩,require_iff.mpr ⟨⟨expected,rfl⟩,.done⟩⟩

def testType (fb : Calls Unit) (kind : Element) (expected : Values.Text)
    (probe : Option Throwing) : Code Unit Unit :=
  require ((Node.concrete kind).callable = true) <|
    require (TypedArrayInstances.typeOf kind = expected) <|
      match probe with
      | none => .done ()
      | some th => expectThrow fb th

def TypeTest (kind : Element) (name : Values.Text) (probe : Option Throwing) :=
  ∀ fb, Flow.VM.Trace expansion (Flow.VM.start (testType fb kind name probe) ())
    (Flow.VM.start (.done ()) ())

theorem type_iff :
    TypeTest kind name probe ↔ (Node.concrete kind).callable = true ∧
    TypedArrayInstances.typeOf kind = name ∧
    ∀ p, probe = some p → Throwing.Raised p := by
  constructor
  · intro all
    have tests := fun fb => require_iff.mp (Flow.VM.execution_iff.mp (all fb))
    let fallback : Calls Unit := fun _ _ _ h => (.typeError,h)
    refine ⟨(tests fallback).1,(require_iff.mp (tests fallback).2).1,?_⟩
    rintro p rfl
    exact raised_iff.mp (throw_iff.mp fun fb => (require_iff.mp (tests fb).2).2)
  · rintro ⟨fn,actual,next⟩ fb
    refine Flow.VM.execution_iff.mpr (require_iff.mpr ⟨fn,require_iff.mpr ⟨actual,?_⟩⟩)
    cases probe with
    | none => exact .done
    | some th => exact throw_iff.mpr (raised_iff.mpr (next th rfl)) fb

end JsProof.Test262.TypedArrayConcreteComposition
