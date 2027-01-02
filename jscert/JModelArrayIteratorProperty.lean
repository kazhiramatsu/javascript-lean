import JModelArrayIteratorTag
import Test262ArrayIteratorProperty
import FlowPropertiesState

/-!
The SameValue assertion and the verifyProperty program share a heap.
The helper re-reads the data field, observes a failed write, then
deletes a configurable descriptor. The final heap is observable.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayIteratorVM
open Objects Test262
open Test262.ArrayIteratorTag (c heap owner instanceId value)
open Test262.ArrayIteratorProperty (trial)
open Test262.StringScripts (getter proto World)
open Test262.PropertyComposition (probe probe_iff final_heap)
open Test262.Properties (Probed)
open ArrayLengthVM (Read read_iff)
variable {p : ArrayIteratorProperty.Program} {t u : World}
  {e : Flow.Expansion World PropertyComposition.Invocation Unit}

def Probe (e : Flow.Expansion World PropertyComposition.Invocation Unit) (t u : World) :=
  Flow.VM.Trace e (Flow.VM.start (probe getter owner Tagging.tagKey value trial false) t)
    (Flow.VM.start (.done ()) u)

theorem probe_exact :
    Probe e t u ↔ Probed getter t owner Tagging.tagKey value trial false u :=
  Flow.VM.execution_iff.trans probe_iff

def Fields (p : ArrayIteratorProperty.Program) :=
  (∀ d, p.expected = some d → Objects.Value.primitive d = value) ∧
    p.writable = false ∧ p.enumerable = false ∧ p.configurable = true

def Verified (p : ArrayIteratorProperty.Program) (u : World) :=
  ∃ t, Observe true (.normal (.primitive (.text p.observed)),t) ∧ Fields p ∧
    ∀ e, Probe e t u

def Checked (p : ArrayIteratorProperty.Program) := ∃ u, Verified p u

theorem outcome_iff :
    Verified p u ↔ Tag (.tag p.observed) ∧ Fields p ∧
      Probed getter heap owner Tagging.tagKey value trial false u := by
  constructor
  · rintro ⟨t,seen,attrs,steps⟩
    cases (Prod.mk.inj (observe_iff.mp seen)).2
    exact ⟨seen,attrs,probe_exact.mp (steps (fun _ => .blocked "unexpected request"))⟩
  · rintro ⟨tag,attrs,steps⟩
    exact ⟨heap,tag,attrs,fun _ => probe_exact.mpr steps⟩

theorem checked_iff : Checked p ↔ ArrayIteratorProperty.Verified p := by
  constructor
  · rintro ⟨u,run⟩
    obtain ⟨tag,⟨x,a,b,cfg⟩,steps⟩ := outcome_iff.mp run
    exact ⟨tag_iff.mp tag,x,a,b,cfg,u,steps⟩
  · rintro ⟨seen,x,a,b,cfg,u,steps⟩
    exact ⟨u,outcome_iff.mpr ⟨tag_iff.mpr seen,⟨x,a,b,cfg⟩,steps⟩⟩

theorem property_check : ArrayIteratorProperty.check p = true ↔ Checked p := by
  refine ⟨fun holds => checked_iff.mpr (ArrayIteratorProperty.verified holds),?_⟩
  rintro ⟨u,run⟩
  obtain ⟨seen,⟨x,a,b,cfg⟩,_⟩ := outcome_iff.mp run
  rw [ArrayIteratorProperty.check,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨check_iff.mp seen,?_,a,b,cfg⟩
  cases arg : p.expected with
  | none => exact .inl rfl
  | some d => exact .inr (congrArg some (Objects.Value.primitive.inj (x d arg)))

theorem final (ok : Verified p u) :
    u = heap.setNode owner (c.holder.erase Tagging.tagKey) := by
  obtain ⟨seen,_,steps⟩ := outcome_iff.mp ok
  have made := (receivers seen).1
  have present := (entry_iff.mp made).1.holder
  obtain ⟨_,node,_,last⟩ := final_heap steps
  cases Option.some.inj (present.symm.trans node)
  exact last

theorem terminal (ok : Verified p u) :
    Objects.Set getter heap owner Tagging.tagKey trial (.object owner) 1 (.normal false,heap) ∧
    Read getter heap owner Tagging.tagKey (.object owner) 1 (.normal value,heap) ∧
    u.node owner = some (c.holder.erase Tagging.tagKey) ∧
    (∀ j, j ≠ owner → u.node j = heap.node j) ∧
    Read getter u instanceId IteratorObjects.nextKey (.object instanceId) 2
      (.normal (.object c.nextId),u) ∧
    (∀ e t, ¬ Probe e u t) := by
  obtain ⟨seen,_,steps⟩ := outcome_iff.mp ok
  obtain ⟨made,ne,child,_,read,_⟩ := receivers seen
  have present := (entry_iff.mp made).1.holder
  have after : u.node owner = some (c.holder.erase Tagging.tagKey) := by
    rw [final ok]
    exact Heap.node_setNode present _
  have frame : ∀ j, j ≠ owner → u.node j = heap.node j := by
    intro j other
    rw [final ok]
    exact Heap.node_setNode_other _ other _
  obtain ⟨_,_,_,_,node,own,_,_,⟨_,_,write,_⟩,_,_,_,last,absent⟩ := steps
  have denied : Objects.Set getter heap owner Tagging.tagKey trial (.object owner) 1
      (.normal false,heap) := ⟨_,.own node own,.readonly⟩
  cases write.deterministic denied
  refine ⟨write,read,after,frame,read_iff.mpr ?_,?_⟩
  · exact ⟨_,.parent ((frame _ ne).trans child) rfl rfl
      (.own after (d := BoxedBrand.link c.nextId) rfl),.data⟩
  · intro e t more
    obtain ⟨_,_,_,_,hit,field,_⟩ := probe_exact.mp more
    cases Option.some.inj (last.symm.trans hit)
    cases absent.symm.trans field

theorem property_file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Bool}
    {src : String} :
    ArrayIteratorProperty.Pass mode src ↔ ∃ a b, Accepted sys s
      (StringRegExpScan.lexCut a b) ArrayIteratorProperty.parse mode src Checked := by
  constructor
  · rintro ⟨a,b,ts,q,lexed,parsed,old⟩
    exact ⟨a,b,accepted_iff.mpr ⟨ts,q,lexed,parsed,checked_iff.mpr old⟩⟩
  · rintro ⟨a,b,ok⟩
    obtain ⟨ts,q,lexed,parsed,seen⟩ := accepted_iff.mp ok
    exact ⟨a,b,ts,q,lexed,parsed,checked_iff.mp seen⟩

end JsProof.JSCert.Registered.ArrayIteratorVM
