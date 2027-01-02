import JModelModuleCoerceRead
import JModelModuleCoerceClient

/-!
Link each argument to its own dependency. Recover both method choices
from the four event traces on any one schedule, and keep the final
batch and notification evidence for every schedule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CoerceFile
open Test262 Test262.DynamicCoerce
open Flow (System Runs)
open Modules (File)
variable {W Q R : Type} {sys : System W Q R} {s : W} {strict : Bool}
  {root left right : File} {p : DynamicCoerce.Program} {a b : View}

def Evidence (sys : System W Q R) (s : W) (strict : Bool) (root left right : File)
    (p : DynamicCoerce.Program) (a b : View) :=
  Runs sys (GoalRead.readAs (Runtime.tokenize strict) DynamicCoerce.parse root.source) s p s ∧
    Modules.Parse.ascii p.firstPath = some left.name ∧
    Modules.Parse.ascii p.secondPath = some right.name ∧ left.name ≠ right.name ∧
    CoerceRead.Exports sys s root.name left a ∧ CoerceRead.Exports sys s root.name right b ∧
    ∀ l r, ∃ u, CoerceClient.Ran p a b l r u ∧ u.effects = logs

theorem evidence_iff : Evidence sys s strict root left right p a b ↔
    Completed strict root left right p a b := by
  rw [Evidence,CoerceRead.caller_iff,CoerceRead.exports_iff,CoerceRead.exports_iff]
  constructor
  · rintro ⟨src,x,y,distinct,l,r,all⟩
    obtain ⟨u,ran,seen⟩ := all false false
    obtain ⟨str,num⟩ := CoerceClient.methods ran seen
    refine ⟨src,x,y,distinct,l,r,str,num,?_⟩
    intro i j
    obtain ⟨v,result,steps⟩ := all i j
    exact ⟨v,CoerceClient.ran_iff.mp result,(CoerceClient.finished_iff result).mpr steps⟩
  · intro h
    refine ⟨h.caller,h.strRequest,h.valRequest,h.distinct,h.strGraph,h.valGraph,?_⟩
    intro i j
    obtain ⟨v,result,steps⟩ := h.done i j
    exact ⟨v,CoerceClient.ran_iff.mpr result,steps.effects⟩

def Observation (sys : System W Q R) (s : W) (strict : Bool) (files : List File) : Prop :=
  ∃ root left right p a b, files = [root,left,right] ∧
      Evidence sys s strict root left right p a b

theorem file (sys : System W Q R) (s : W) (strict : Bool) (files : List File) :
    DynamicCoerce.Pass strict files ↔
    Observation sys s strict files := by
  unfold Observation
  constructor
  · rintro ⟨root,left,right,p,a,b,eq,h⟩; exact ⟨_,_,_,_,_,_,eq,evidence_iff.mpr h⟩
  · rintro ⟨root,left,right,p,a,b,eq,h⟩; exact ⟨_,_,_,_,_,_,eq,evidence_iff.mp h⟩

def Method (v : View) (hint : Objects.Conversion.Hint) (e : Expected) :=
  ∃ slot : Slot, CoerceRead.Member v.live (methodName hint) (.value slot.method) ∧
    CoerceRead.Member v.live (methodName (other hint)) (.value ModuleLive.undef) ∧
    Runs Flow.Linear.machine (ModuleLiveComposition.invoke slot.site
      (.ordinary (.basic slot.result)) .apply) v.live.slots
      (.value (.scalar slot.result)) v.live.slots ∧
    finish hint slot.result = some e.preferred ∧
    finish (other hint) slot.result = some e.alternate

theorem selected (h : Evidence sys s strict root left right p a b) :
    Method a .string p.left ∧ Method b .number p.right := by
  have src := evidence_iff.mp h
  exact ⟨CoerceRead.invoked src.strObservations h.2.2.2.2.1,
    CoerceRead.invoked src.valObservations h.2.2.2.2.2.1⟩

theorem requests (h : Evidence sys s strict root left right p a b) (l r : Bool) :
    ∃ u, CoerceClient.Ran p a b l r u ∧ u.done = [[]] ∧ u.effects = logs ∧
      u.imports.requests = [⟨0,.literal p.firstPath,p.firstPath,[]⟩,
        ⟨1,.literal p.secondPath,p.secondPath,[]⟩] ∧
      u.imports.tasks.unhandled = [] ∧ u.imports.tasks.queue = [] := by
  obtain ⟨u,run,events⟩ := h.2.2.2.2.2.2 l r
  have ok := (CoerceClient.finished_iff run).mpr events
  exact ⟨u,run,ok.done,events,ok.responses.2.2⟩

end JsProof.JSCert.Registered.CoerceFile
