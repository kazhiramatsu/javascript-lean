import FlowClassKeyDispatch
import FlowClassLinearGuard

/-! The restricted conversion path inspects both method slots, checks
    callability, and invokes toString once. A derivation for this path
    also gives the complete ToPrimitive VM derivation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperKey.KeyFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open CompoundAccess (constant)
open SuperMethod.MethodFlow (Code Answer Dispatcher make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Flow.Linear.Commands (receipt)
open ObjectBox.BoxFlow (load load_effect)
open Flow.Linear (insisting returning fetching joined)

def route (s : Site) : Code Unit :=
  (load s.index (.symbol 11)).bind fun exotic =>
  insist (decide (exotic = .undef)) <|
  (load s.index Conversion.toStringKey).bind fun method =>
  insist (decide (method = .object s.convert)) <|
  .read fun h =>
  insist (s.operations.callable h method) <|
  (invoke s method (.object s.index) []).bind fun
    | .normal value => insist (decide (value = str "p")) (.done ())
    | _ => .blocked "abrupt toString"

theorem route_iff {s t} :
    Flow.Runs machine (route s) s.heap () t ↔ s.Route t := by
  rw [route,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨v,_,first,rest⟩
    obtain ⟨initial,rfl⟩ := (returning (load_effect ..)).mp first
    obtain ⟨eq,rest⟩ := insisting.mp rest
    obtain ⟨_,_,second,rest⟩ := Flow.Runs.bind_iff.mp rest
    cases of_decide_eq_true eq
    obtain ⟨fn,rfl⟩ := (returning (load_effect ..)).mp second
    obtain ⟨eq,rest⟩ := insisting.mp rest
    cases of_decide_eq_true eq
    obtain ⟨callable,rest⟩ := insisting.mp (Flow.Runs.read_iff.mp rest)
    obtain ⟨status,_,call,rest⟩ := joined.mp rest
    rw [invoke_effect] at call
    cases status with
    | normal val =>
      obtain ⟨eq,done⟩ := insisting.mp rest
      cases of_decide_eq_true eq
      cases done
      exact ⟨initial,fn,callable,call⟩
    | _ => cases rest
  · intro ok
    refine ⟨_,_,(returning (load_effect ..)).mpr ⟨ok.absent,rfl⟩,
      insisting.mpr ⟨decide_eq_true rfl,Flow.Runs.bind_iff.mpr ⟨_,_,
        (returning (load_effect ..)).mpr ⟨ok.method,rfl⟩,insisting.mpr
          ⟨decide_eq_true rfl,.read (insisting.mpr ⟨ok.callable,?_⟩)⟩⟩⟩⟩
    exact joined.mpr ⟨.normal (str "p"),t,(invoke_effect ..).trans ok.called,
      insisting.mpr ⟨decide_eq_true rfl,.done⟩⟩

theorem converts {s t} (ran : Flow.Runs machine (route s) s.heap () t) :
    Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start (Flow.Coercion.run (methods s) 11 (some .string) (.object s.index)) s.heap)
      (Flow.VM.start (.done (.normal (str "p"))) t) :=
  Flow.VM.execution_iff.mpr ((Flow.Coercion.converts (models s)).mpr
    (route_iff.mp ran).converts)

def hasParent (obj parent : ObjectId) : Code Unit :=
  .read fun h => fetch (h.node obj) fun o =>
    insist (decide (o.prototype = some parent)) (.done ())

theorem parent_read (obj p h) :
    effect (hasParent obj p) h = (SuperKey.hasParent h obj p).map fun _ => receipt h := by
  rw [hasParent,effect,SuperKey.hasParent]
  cases h.node obj with
  | none => rfl
  | some o =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    cases decide (o.prototype = some p) <;> rfl

def capture (s : Site) : Code Unit :=
  (enter s).bind fun _ =>
  insist (decide (s.first.id ≠ s.second.id)) <|
  (hasParent s.home s.first.id).bind fun _ =>
  (route s).bind fun _ =>
  hasParent s.home s.second.id

theorem capture_effect (s) :
    effect (capture s) s.heap = s.capture.map receipt := by
  have selected : effect (route s) s.heap = s.converted.map receipt :=
    Flow.Linear.to_effect fun _ => route_iff.trans converted_iff.symm
  rw [capture,sequence,enter_effect,Site.capture]
  cases s.enter with
  | false => rfl
  | true =>
    rw [ite_eq_left (Eq.refl true)]
    dsimp only [receipt,Option.bind_eq_bind,Option.bind_some]
    cases decide (s.first.id ≠ s.second.id) with
    | false => rfl
    | true =>
      dsimp only [insist,guard,Option.pure_def]
      rw [ite_eq_left (Eq.refl true),ite_eq_left (Eq.refl true)]
      dsimp only [Option.bind_some]
      rw [sequence,parent_read]
      cases SuperKey.hasParent s.heap s.home s.first.id with
      | none => rfl
      | some _ =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,receipt]
        rw [sequence,selected]
        cases s.converted with
        | none => rfl
        | some t =>
          dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,receipt]
          rw [parent_read]
          cases SuperKey.hasParent t s.home s.second.id <;> rfl

end JsProof.Test262.SuperKey.KeyFlow
