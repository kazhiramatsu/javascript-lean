import FlowKeyedShapeTrial

/-!
Evaluate both descriptor field checks before any write attempt.
The delete probe runs in the heap returned by that attempt. This
profile observes the deletion but does not restore the slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedShapeComposition
open Values Objects Flow.Linear KeyedShape
open GeneratorMeta (V key flag num str Probe repack)
open KeyedTable (Brand Initial)
open KeyedTableComposition (expect)
open ObjectBox (World)
open KeyedGate (Trace)
variable {s : Site} {h t : World} {p : Pair} {d : Datum} {q : Probe} {a b : Claim}
  {x : Brand} {args : Initial} {expected writes : Bool} {i : ObjectId} {k : Key}
  {prog : KeyedShape.Program} {use : Helper} {strict : Bool}


def claim (p : Pair) (s : Site) (a : Claim) : Query.Op Unit :=
  fetch (actual p s a.part) fun v => insist (decide (v = .primitive a.expected)) (.done ())

theorem claim_iff :
    Query.eval (claim p s a) = some () ↔ actual p s a.part = some (.primitive a.expected) := by
  rw [claim,Query.lookup]
  constructor
  · intro ok
    obtain ⟨v,found,rest⟩ := GeneratorMeta.unpack ok
    exact found.trans (congrArg some (of_decide_eq_true ((Query.require_iff ..).mp rest).1))
  · intro found
    exact repack found ((Query.require_iff ..).mpr ⟨decide_eq_true rfl,rfl⟩)

theorem claim_complete (ok : actual p s a.part = some (.primitive a.expected)) :
    KeyedShape.claim p s a = some () :=
  repack ok (by rw [decide_eq_true rfl];rfl)

def visibility (h : World) (s : Site) : Query.Op Unit :=
  fetch (h.node s.owner) fun o =>
  insist (decide (o.own s.key = some s.d)) <|
    KeyedProbe.discard (graph h) (GeneratorMetaComposition.erase s.owner s.key true)

theorem visible_complete (ok : VisibleChecks h s) : KeyedShape.visibility h s = some () := by
  obtain ⟨⟨_,node,field⟩,_,_,del⟩ := ok
  exact repack node (repack (x := ()) (by rw [decide_eq_true field];rfl)
    (repack (KeyedProbe.delete_complete del) rfl))

theorem visibility_iff : Query.eval (visibility h s) = some () ↔ VisibleChecks h s := by
  have eq : Query.eval (visibility h s) = KeyedShape.visibility h s := by
    rw [visibility,Query.lookup,KeyedShape.visibility]
    apply continue_eq;intro _
    rw [Query.test];apply continue_eq;intro _
    rw [KeyedProbe.discard,Query.bind,Query.run,GeneratorMetaComposition.erase_eq]
    cases GeneratorMeta.deleteCheck (graph h).heap s.owner s.key true <;> rfl
  rw [eq];exact ⟨visibleChecks,visible_complete⟩

def trialStep (s : Site) (writes : Bool) : Code World Unit :=
  if writes then readonly s else .done ()

theorem trial_iff :
    Trace (trialStep s writes) h () t ↔ (if writes then Readonly h s t else t = h) := by
  cases writes with
  | true => exact readonly_iff
  | false =>
    exact ⟨fun ran => (KeyedSchedule.finish.mp ran).2.symm,
      fun eq => KeyedSchedule.finish.mpr ⟨rfl,Eq.symm eq⟩⟩

def descriptor (s : Site) (a b : Claim) (writes : Bool) : Query.Op Unit :=
  (inspect realm s).bind fun p =>
  (claim p s a).bind fun _ =>
  (claim p s b).bind fun _ =>
  (isolate p.heap (trialStep s writes)).bind fun (_,h) => visibility h s

theorem descriptor_iff :
    Query.eval (descriptor s a b writes) = some () ↔ Accessor s a b writes := by
  rw [descriptor,bind_iff]
  constructor
  · rintro ⟨p,desc,ok⟩
    obtain ⟨l,ok⟩ := (Query.then_iff ..).mp ok
    obtain ⟨r,ok⟩ := (Query.then_iff ..).mp ok
    obtain ⟨⟨⟨⟩,h⟩,step,vis⟩ := bind_iff.mp ok
    rw [Query.run] at step
    exact ⟨p,h,inspect_iff.mp desc,claim_iff.mp l,claim_iff.mp r,trial_iff.mp (trace_iff.mpr step),
      visibility_iff.mp vis⟩
  · rintro ⟨p,h,desc,l,r,step,vis⟩
    refine ⟨p,inspect_iff.mpr desc,(Query.then_iff ..).mpr ⟨claim_iff.mpr l,
      (Query.then_iff ..).mpr ⟨claim_iff.mpr r,bind_iff.mpr
        ⟨((),h),?_,visibility_iff.mpr vis⟩⟩⟩⟩
    rw [Query.run];exact trace_iff.mp (trial_iff.mpr step)

theorem descriptor_complete (ok : Accessor s a b writes) :
    KeyedShape.descriptor s a b writes = some () := by
  obtain ⟨p,h,desc,l,r,step,vis⟩ := ok
  have ready : KeyedShape.trialStep p s writes = some h := by
    cases writes with
    | true => exact readonly_complete step
    | false => exact congrArg some (Eq.symm step)
  exact repack (inspect_complete desc) (repack (claim_complete l)
    (repack (claim_complete r) (repack ready (visible_complete vis))))

end JsProof.Test262.KeyedShapeComposition
