import JSourcePushGetterModern

/-! Compare both results and the newly created descriptor. Each side supplies its own intermediate heap. The legacy side also derives the enclosing statement block. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}


open JsProof.Test262

theorem Push.x_valid : Text.Representable Push.xKey := by
  refine ⟨?_,by decide⟩
  intro a h
  simp [Push.xKey] at h
  subst a
  decide

theorem Push.x_apart : StringBox.name ≠ Push.xKey := by decide

/-- The two reads share a heap on both sides. The second one is an
    ordinary data read and does not mutate the heap further. -/
def Push.ModernPair (other : Objects.Calls EditScripts.State) (a b : Objects.Value)
    (length : Option Descriptor) : Prop :=
  ∃ t, Objects.Get (Push.instrument other) Push.graph Push.childId (.string Push.xKey)
      (.object Push.childId) 2 (.normal a,t) ∧
    Objects.Get (Push.instrument other) t Push.childId Objects.Assign.lengthKey
      (.object Push.childId) 1 (.normal b,t) ∧
    (t.node Push.childId).bind (fun o => o.own Objects.Assign.lengthKey) = length ∧
    t.node Push.holderId = Push.graph.node Push.holderId ∧ t ≠ Push.graph

theorem Push.modern_pair (other : Objects.Calls EditScripts.State) (a b : Objects.Value)
    (length : Option Descriptor) :
    Push.ModernPair other a b length ↔
      a = Push.zeroValue ∧ b = Push.zeroValue ∧ length = some (.fresh Push.zeroValue) := by
  obtain ⟨_,field,holder,diff⟩ := Push.modern_fields
  constructor
  · rintro ⟨t,first,next,found,_,_⟩
    have eq := first.deterministic (Push.modern_get other)
    unfold Push.editAnswer at eq
    obtain ⟨value,rfl⟩ := Prod.mk.inj eq
    have last := next.deterministic (Push.modern_follow (Push.instrument other))
    exact ⟨Objects.Completion.normal.inj value,Objects.Completion.normal.inj (Prod.mk.inj last).1,
      found.symm.trans field⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨_,Push.modern_get other,Push.modern_follow _,field,holder,diff⟩

def Push.LegacyPair (cfg : Input) (strict dot named : Bool) (a b : Objects.Value)
    (length : Option Descriptor) : Prop :=
  let s := Push.beforeGet Push.x_valid.1
  let cx := Receiver.context 65538 strict
  ∃ t : E .t_state, StateOK t.val ∧
    Execution.Derives cfg (.stat s cx (Receiver.command Push.x_valid.1 dot)
      (F.out_ter_2 t (StringPut.item a))) ∧
    Execution.Derives cfg (.stat t cx (Receiver.command StringBox.name_valid named)
      (F.out_ter_2 t (StringPut.item b))) ∧
    Execution.Derives cfg (.stat s cx (Push.observe Push.x_valid.1 dot named)
      (F.out_ter_2 t (StringPut.item b))) ∧
    Property.readOwn t.val (Heap.address 2) Objects.Assign.lengthKey = length ∧
    getObj t.val (loc 65537) = getObj s.val (loc 65537) ∧ t ≠ s

theorem Push.return_equal {v w : Objects.Value}
    (eq : normalOut st.val (.val v) = normalOut post.val (.val w)) :
    st = post ∧ v = w := by
  refine ⟨Subtype.ext (congrArg (fun r => r.atN 0) eq),?_⟩
  exact T.val.inj (congrArg (fun r => (r.atN 1).atN 1) eq)

theorem Push.legacy_pair (cfg : Input) (strict dot named : Bool) (a b : Objects.Value)
    (length : Option Descriptor) :
    Push.LegacyPair cfg strict dot named a b length ↔
      a = Push.zeroValue ∧ b = Push.zeroValue ∧ length = some (.fresh Push.zeroValue) := by
  have valid := Push.x_valid
  have apart := Push.x_apart
  obtain ⟨frame,field,holder,diff⟩ := Push.getter_frame valid.1 apart cfg (Receiver.context 65538 strict)
  have one := Push.getter_statement valid apart cfg strict dot
  have two := Push.read_statement valid.1 apart cfg strict named
  constructor
  · rintro ⟨t,ok,first,next,_,found,_,_⟩
    have image := PropertyRef.out_eq ok.clean (StringPut.value a)
    obtain ⟨same,left⟩ := Push.return_equal (w := Push.zeroValue)
      (image.symm.trans ((one _).mp first))
    subst t
    have right := Push.return_equal (w := Push.zeroValue)
      ((PropertyRef.out_eq ok.clean (StringPut.value b)).symm.trans ((two _).mp next))
    exact ⟨left,right.2,found.symm.trans field⟩
  · rintro ⟨rfl,rfl,rfl⟩
    have image := PropertyRef.out_eq frame.state.clean (StringPut.value Push.zeroValue)
    exact ⟨_,frame.state,(one _).mpr image,(two _).mpr image,
      (Push.observe_iff valid apart cfg strict dot named _).mpr image,field,holder,diff⟩

theorem Push.getter_agreement (cfg : Input) (strict dot named : Bool)
    (other : Objects.Calls EditScripts.State) (a b : Objects.Value) (length : Option Descriptor) :
    Push.LegacyPair cfg strict dot named a b length ↔ Push.ModernPair other a b length := by
  rw [Push.legacy_pair,Push.modern_pair]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.x_valid
#print axioms JsProof.JSCert.Source.Push.x_apart
#print axioms JsProof.JSCert.Source.Push.modern_pair
#print axioms JsProof.JSCert.Source.Push.return_equal
#print axioms JsProof.JSCert.Source.Push.legacy_pair
#print axioms JsProof.JSCert.Source.Push.getter_agreement
