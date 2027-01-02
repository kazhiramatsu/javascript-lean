import FlowClassRegExpKindCreate
import FlowClassLineage

/-! OrdinaryHasInstance checks callability before loading the prototype.
    The reverse traversal performed by isPrototypeOf has a different
    receiver. Both checks use the chain in the actual post-creation heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpKind.KindFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms fetch)
open StringFlags (Realm)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpModifier.ModifierFlow (createPlan create_iff reconstruct scopeAfter)
open RegExpModifier (Source Entered entered)
open StringScripts.StringFlow (Code allocate)
open RegExpMatch.AccessFlow (check check_effect checked path path_effect resolves)
open PrimitiveDispatch (Mode capable fresh)
open RegExpInvalid (harnessName)

open Flow.PrototypeGraph (contains contains_effect inherited inherited_effect)
open RegExpMatch.AccessFlow (check)

def instanceTest (r : Frame) (x : Family) (b : Bool) : Code Unit :=
  (path [x.global,x.hook]).bind fun _ =>
    (expectTrue (r.caps.callable hasFn)).bind fun _ =>
    (expectTrue (r.caps.callable x.id)).bind fun _ =>
    (RegExpMatch.AccessFlow.check x.prototype).bind fun _ =>
    (contains r.id x.origin).bind fun hit => expectTrue (decide (hit = b))

theorem instance_iff {r x b t} :
    Runs machine (instanceTest r x b) r.heap () t ↔
      Observed r (.instanceOf x b) ∧ t = r.heap := by
  rw [instanceTest,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,paths,next⟩
    obtain ⟨pair,rfl⟩ := (path_effect ..).run.mp paths
    obtain ⟨_,_,guarded,next⟩ := Runs.bind_iff.mp next
    obtain ⟨method,rfl⟩ := (Confirms.test ..).run.mp guarded
    obtain ⟨_,_,guarded,next⟩ := Runs.bind_iff.mp next
    obtain ⟨ctor,rfl⟩ := (Confirms.test ..).run.mp guarded
    obtain ⟨_,_,read,next⟩ := Runs.bind_iff.mp next
    obtain ⟨proto,rfl⟩ := (check_effect ..).run.mp read
    obtain ⟨v,_,walk,yes⟩ := Flow.Linear.joined.mp next
    obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp yes
    cases of_decide_eq_true ok
    rw [contains_effect] at walk
    cases hit : Lineage.contains r.heap r.id x.origin with
    | none => rw [hit] at walk; cases walk
    | some a =>
      rw [hit] at walk
      cases walk
      cases resolves.mp pair with | cons base tail =>
      cases tail with | cons hook _ =>
      exact ⟨.instanceOf (.cons base (.cons hook (.cons (checked.mp proto) .nil)))
        method ctor hit (Lineage.contains_iff hit),rfl⟩
  rintro ⟨obs,rfl⟩
  cases obs with | instanceOf paths method ctor hit _ =>
  cases paths with | cons base tail =>
  cases tail with | cons hook last =>
  cases last with | cons proto _ =>
  refine ⟨(),_,(path_effect ..).run.mpr ⟨resolves.mpr (.cons base (.cons hook .nil)),rfl⟩,
    .bind ((Confirms.test ..).run.mpr ⟨method,rfl⟩) (.bind ((Confirms.test ..).run.mpr
      ⟨ctor,rfl⟩) (.bind ((check_effect ..).run.mpr ⟨checked.mpr proto,rfl⟩) ?_))⟩
  apply Flow.Linear.joined.mpr
  refine ⟨b,r.heap,?_,(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩
  rw [contains_effect,hit]
  rfl

def protoTest (r : Frame) (x : Family) (b : Bool) : Code Unit :=
  (path (prototypePath x)).bind fun _ =>
    (expectTrue (r.caps.callable isProtoFn)).bind fun _ =>
    (inherited boxing (.object x.origin) (.object r.id)).bind fun
    | .normal hit => expectTrue (decide (hit = b))
    | _ => .blocked "prototype test threw"

theorem proto_iff {r x b t} :
    Runs machine (protoTest r x b) r.heap () t ↔
      Observed r (.isPrototypeOf x b) ∧ t = r.heap := by
  rw [protoTest,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,paths,next⟩
    obtain ⟨reads,rfl⟩ := (path_effect ..).run.mp paths
    obtain ⟨_,_,guarded,next⟩ := Runs.bind_iff.mp next
    obtain ⟨method,rfl⟩ := (Confirms.test ..).run.mp guarded
    obtain ⟨v,_,walk,yes⟩ := Flow.Linear.joined.mp next
    rw [inherited_effect] at walk
    change (Lineage.contains r.heap r.id x.origin).bind
      (fun hit => some (Objects.Completion.normal hit,r.heap)) = some (v,_) at walk
    cases hit : Lineage.contains r.heap r.id x.origin with
    | none => rw [hit] at walk; cases walk
    | some a =>
      rw [hit] at walk
      cases walk
      obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp yes
      cases of_decide_eq_true ok
      exact ⟨.isPrototypeOf (resolves.mp reads) method
        (prototype_call hit) (Lineage.contains_iff hit),rfl⟩
  rintro ⟨obs,rfl⟩
  cases obs with | isPrototypeOf paths method hit _ =>
  refine ⟨(),_,(path_effect ..).run.mpr ⟨resolves.mpr paths,rfl⟩,
    .bind ((Confirms.test ..).run.mpr ⟨method,rfl⟩) ?_⟩
  exact Flow.Linear.joined.mpr ⟨.normal b,r.heap,(inherited_effect ..).trans hit,
    (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

end JsProof.Test262.RegExpKind.KindFlow
