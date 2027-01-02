import FlowClassRegExpResultFields

/-! Allocate a fresh closure over the actual result object. A successful ordinary Set installs it as exec on the previously created matcher. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpResult.ResultFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (path_effect resolves assign assign_effect assigned)
open RegExpProtocol.ProtocolFlow (matcher matcher_models observe observe_iff)
open RegExpArray.ArrayFlow (create create_effect)
open RegExpIterator (functionPrototype)

open StringMatchIterator (builtinExec)
open RegExpExec (execKey)

def boot := start RegExpProtocol.initial

def setupPlan (pat : RegExpSyntax.Literal) (fields : Fields) : Build Context :=
  (heap.embed (create pat)).bind fun c =>
  (object field fields).bind fun i =>
  (heap.embed (allocate (proto functionPrototype))).bind fun fn =>
  (expectTrue (decide (fn ≠ builtinExec))).bind fun _ =>
  (heap.embed (assign c.id execKey (.object fn))).bind fun _ =>
    .read fun x => .done ⟨⟨c,pat.flags⟩,i,fn,x.env.methods,x.poisons⟩

theorem assign_iff {i k v h t} :
    Runs machine (assign i k v) h () t ↔ Objects.Set StringScripts.getter h i k v (.object i) 3 (.normal true,t) := by
  rw [Flow.Linear.runs_iff,assign_effect,← assigned]
  cases RegExpMatchReject.put h i k v with
  | none => exact ⟨fun eq => (by cases eq),fun eq => by cases eq⟩
  | some u => exact ⟨fun eq => by cases eq; rfl,fun eq => by cases eq; rfl⟩

theorem create_iff {pat h c t} :
    Runs machine (create pat) h c t ↔ RegExpCursor.create pat h = (c,t) := by
  rw [Flow.Linear.runs_iff,create_effect,Option.some.injEq]

theorem prepared {pat fs c u} :
    (∃ y, Runs machine (setupPlan pat fs) boot c y ∧ y.heap = u) ↔ Ready pat fs c u := by
  constructor
  · rintro ⟨y,run,rfl⟩
    obtain ⟨rx,x₀,started,rest⟩ := Runs.bind_iff.mp run
    obtain ⟨h,allocated,eq⟩ := heap.frame.mp started
    subst x₀
    obtain ⟨i,x,built,next⟩ := Runs.bind_iff.mp rest
    obtain ⟨fn,x₁,allocatedFn,next⟩ := Runs.bind_iff.mp next
    obtain ⟨t,made,eq⟩ := heap.frame.mp allocatedFn
    subst x₁
    obtain ⟨_,x₂,guarded,next⟩ := Runs.bind_iff.mp next
    obtain ⟨ok,eq⟩ := (Confirms.test ..).run.mp guarded
    subst x₂
    obtain ⟨_,x₃,written,done⟩ := Runs.bind_iff.mp next
    obtain ⟨u,put,eq⟩ := heap.frame.mp written
    subst x₃
    rw [Runs.read_iff] at done
    cases done
    have fresh := Flow.Linear.runs_iff.mp made
    change some (closure x) = some (fn,t) at fresh
    have absent := x.heap.allocate_fresh (proto functionPrototype)
    change x.heap.node (closure x).1 = none at absent
    rw [Option.some.inj fresh] at absent
    exact ⟨h,x,t,create_iff.mp allocated,rfl,(object_iff field_effect).mp built,
      Option.some.inj fresh,absent,of_decide_eq_true ok,rfl,rfl,assign_iff.mp put⟩
  rintro ⟨h,x,t,created,flags,built,allocated,_,fresh,methods,poisons,put⟩
  refine ⟨x.withHeap u,?_,rfl⟩
  refine Runs.bind_iff.mpr ⟨_,start h,heap.frame.mpr ⟨h,create_iff.mpr created,rfl⟩,
    Runs.bind_iff.mpr ⟨_,x,(object_iff field_effect).mpr built,?_⟩⟩
  refine Runs.bind_iff.mpr ⟨c.fn,x.withHeap t,heap.frame.mpr
    ⟨t,Flow.Linear.runs_iff.mpr (congrArg some allocated),rfl⟩,?_⟩
  refine Runs.bind_iff.mpr ⟨_,_,(Confirms.test ..).run.mpr ⟨decide_eq_true fresh,rfl⟩,
    Runs.bind_iff.mpr ⟨_,x.withHeap u,heap.frame.mpr ⟨u,assign_iff.mpr put,rfl⟩,
      Runs.read_iff.mpr ?_⟩⟩
  rw [Runs.done_iff]
  exact ⟨by rw [← flags]; change Context.mk _ _ _ x.env.methods x.poisons = c
            rw [← methods,← poisons],rfl⟩

end JsProof.Test262.RegExpResult.ResultFlow
