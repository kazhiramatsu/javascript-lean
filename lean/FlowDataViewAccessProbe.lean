import FlowDataViewAccessFields
import FlowBuiltinProbeAccessor

/-!
Descriptor verification tests absence of a setter and the claimed type,
then removes the configurable accessor without calling it. The tag test
executes on a fresh holder in every starting heap and returns the exact
heap after its non-writable probe and successful deletion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewAccessComposition
open Values Objects Objects.DataViews DataViewAccess
open TypedArrayBrands (V)
open PropertyComposition (Invocation)
open Flow (Runs)
variable {g : Getter} {bare : Bool} {expected : DataViews.Error}
  {h t : Heap Unit} {observer : Calls Unit} {sys : Flow.System (Heap Unit) Invocation Unit}
  {claims : Claims} {text : Values.Text} {target : DataViewBrand.Target}
  {p : DataViewAccess.Program} {strict helper : Bool}


open PropertyComposition (observe observe_iff seq seq_iff expect_step probe probe_iff)
open Flow.ObjectEffect (require)

def inspect (g : Getter) (setter : Bool) (ty : Values.Text) : Code Unit :=
  seq (require setter) <|
  seq (require (decide (ty = Assignments.ascii "function"))) <|
  BuiltinProbeComposition.accessor DataViewDirect.prototype (key g) (address g)

def Inspection (g : Getter) (setter : Bool) (ty : Values.Text) : Prop :=
  Extracts g ∧ Trace (call g) (inspect g setter ty) heap () (deleted g)

theorem inspection_iff {setter : Bool} :
    Inspection g setter text ↔ Inspected g setter text := by
  rw [Inspection,extracts_iff,Trace,Flow.VM.execution_iff,inspect,expect_step,expect_step,
    decide_eq_true_eq,BuiltinProbeComposition.accessor_iff]
  constructor
  · rintro ⟨desc,yes,eq,original,last,node,_,hidden,gone,found,none⟩
    cases Option.some.inj (slot.symm.trans node)
    cases Option.some.inj ((attributes g).2.2.1.symm.trans found)
    exact ⟨desc,yes,eq,hidden,gone,found,none⟩
  · rintro ⟨desc,yes,eq,hidden,gone,found,none⟩
    exact ⟨desc,yes,eq,_,_,slot,own g,hidden,gone,found,none⟩

def checks (text : Values.Text) (c : Claims) (rest : Code Unit) : Code Unit :=
  seq (require (decide (text = Assignments.ascii "DataView"))) <|
  seq (require (!c.writable)) <|
  seq (require (!c.enumerable)) <|
  seq (require c.configurable) <|
  seq (require (c.tagStatement.expects tagValue)) rest

theorem checks_iff {rest : Code Unit} :
    Runs sys (checks text claims rest) h () t ↔
      checkTag text claims = true ∧ Runs sys rest h () t := by
  rw [checks,expect_step,expect_step,expect_step,expect_step,expect_step,checkTag]
  simp only [Bool.and_eq_true,and_assoc]

def trial := TypedArrayBrands.string "unlikelyValue"

def tagProbe (observer : Calls Unit) (text : Values.Text) (c : Claims) : Code Unit :=
  .read fun h =>
    let (i,u) := h.allocate tagged
    .write u <|
      seq (observe observer i tag tagValue true) <|
      checks text c (probe observer i tag tagValue trial false)

def finalHeap (h : Heap Unit) :=
  let (i,u) := h.allocate tagged
  u.setNode i (tagged.erase tag)

theorem prior :
    Get observer (h.allocate tagged).2 (h.allocate tagged).1 tag
      (.object (h.allocate tagged).1) 1 (.normal tagValue,(h.allocate tagged).2) :=
  (tag_hidden h observer).1

theorem tag_probe_iff :
    Trace observer (tagProbe observer text claims) h () t ↔
      checkTag text claims = true ∧ Properties.Probed observer (h.allocate tagged).2
        (h.allocate tagged).1 tag tagValue trial false t := by
  rw [Trace,Flow.VM.execution_iff,tagProbe,Flow.Runs.read_iff,Flow.Runs.write_iff,seq_iff]
  constructor
  · rintro ⟨_,first,more⟩
    obtain ⟨_,read,_⟩ := observe_iff.mp first
    cases read.deterministic prior
    obtain ⟨ok,ran⟩ := checks_iff.mp more
    exact ⟨ok,probe_iff.mp ran⟩
  · rintro ⟨ok,ran⟩
    exact ⟨_,observe_iff.mpr ⟨_,prior,(Properties.same_iff _ _).mpr rfl⟩,
      checks_iff.mpr ⟨ok,probe_iff.mpr ran⟩⟩

theorem final (ran : Trace observer (tagProbe observer text claims) h () t) :
    t = finalHeap h := by
  obtain ⟨o,node,_,last⟩ := PropertyComposition.final_heap (tag_probe_iff.mp ran).2
  cases Option.some.inj ((h.node_allocate tagged).symm.trans node)
  exact last

def Tag (text : Values.Text) (claims : Claims) :=
  ∀ h observer, Trace observer (tagProbe observer text claims) h () (finalHeap h)

theorem tag_iff : Tag text claims ↔ Tagged text claims := by
  constructor
  · intro ok
    exact tagged_iff.mp (tag_probe_iff.mp (ok heap (call .buffer))).1
  · intro ok h observer
    have checked := tagged_iff.mpr ok
    obtain ⟨_,_,_,_,_,all⟩ := ok
    obtain ⟨_,_,ran⟩ := all h observer
    have yes := tag_probe_iff.mpr ⟨checked,ran⟩
    exact final yes ▸ yes

end JsProof.Test262.DataViewAccessComposition
