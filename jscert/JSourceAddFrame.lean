import JSourceAddAbove
import JSourceDefineSource

/-! Formalize the setup by the actual success path of CanPut and Put.
    The definition-only frame is an equivalent intermediate statement.
    It is not required as an input to the new setup. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor sampleClass methodEntry)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m t : T}
  {v : Objects.Value} {str word : Text} {r : Getter}
  {out : E .t_out} {d : Option Descriptor}

open JsProof.Test262
open JsProof.Test262.StringExotic (Setup Assertion Subscript Program)
open JsProof.Test262.BoxedBrand (Receiver Family freshId World State)
variable {p : Setup} {a : Assertion} {x : Datum} {program : StringExotic.Program} {helpers : Bool}

variable {mode : Bool} {post : E .t_state}


structure StringAdd.Frame (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) (p : Setup)
    (post : E .t_state) (l : E .t_object_loc) : Prop where
  valid : Text.Valid p.text
  size : p.text.length ≤ Arrays.maxLength
  invoked : Typed.Derives cfg (StringGet.entry p valid cx) ∧
    Execution.Derives cfg (StringGet.entry p valid cx)
  started : StringGet.Starts cfg cx p valid
  pointer : l = StringBox.pointer valid
  unchanged : p.write = none → post = StringBox.final valid
  changed : ∀ k x, p.write = some (k,x) →
    p.construct = true ∧ DescriptorScripts.freshField k = true ∧
    ∃ name : Text.Valid k, StringAdd.Run cfg (StringBox.final valid) cx l
      (HeapReplay.key name) x mode (F.out_void_1 post)

theorem StringAdd.frame_iff :
    StringAdd.Frame cfg cx mode p post l ↔ StringDefine.Frame cfg cx mode p post l := by
  constructor
  · intro report
    refine ⟨report.valid,report.size,report.invoked,report.started,report.pointer,
      report.unchanged,?_⟩
    intro word x set
    obtain ⟨obj,licensed,key,step⟩ := report.changed word x set
    refine ⟨obj,licensed,key,?_⟩
    simp only [report.pointer] at step ⊢
    exact (StringAdd.fresh (StringGet.allocate report.valid report.size) rfl key
      (StringDefine.available licensed)).mp step
  · intro report
    refine ⟨report.valid,report.size,report.invoked,report.started,report.pointer,
      report.unchanged,?_⟩
    intro word x set
    obtain ⟨obj,licensed,key,step⟩ := report.changed word x set
    refine ⟨obj,licensed,key,?_⟩
    simp only [report.pointer] at step ⊢
    exact (StringAdd.fresh (StringGet.allocate report.valid report.size) rfl key
      (StringDefine.available licensed)).mpr step

theorem StringAdd.both (cfg : Input) (cx : E .t_execution_ctx)
    (made : StringExotic.Created p.text) (h : p.write = some (word,x))
    (obj : p.construct = true) (licensed : DescriptorScripts.freshField word = true)
    (name : Text.Valid word) (call : Calls BoxedBrand.State) (world : World) :
    Objects.Set call (StringExotic.heap p.text) freshId (.string word)
      (.primitive x) (.object freshId) 3 (.normal true,world) ↔
    world = p.after ∧ ∃ post l,
      StringAdd.Frame cfg cx false p post l ∧ StringAdd.Frame cfg cx true p post l := by
  simp only [StringAdd.frame_iff]
  exact StringDefine.both cfg cx made h obj licensed name call world

theorem StringAdd.unique {cfg' : Input} {cx' : E .t_execution_ctx}
    {mode' : Bool} {other : E .t_object_loc}
    (a : StringAdd.Frame cfg cx mode p st l)
    (b : StringAdd.Frame cfg' cx' mode' p post other) : st = post ∧ l = other :=
  StringDefine.unique (StringAdd.frame_iff.mp a) (StringAdd.frame_iff.mp b)

def StringAdd.Writes (f : StringAdd.Frame cfg cx mode p post l) (word : Text) (x : Datum) : Prop :=
    ∃ name : Text.Valid word,
      let st := StringBox.final f.valid
      let key := HeapReplay.key name
      (∀ out, StringAdd.Run cfg st cx l key x mode out ↔ out = F.out_void_1 post) ∧
      (∀ out, StringPut.Original cfg st cx l key (.primitive x) mode out ↔
        word ≠ Restore.decimalUnits ∧ out = F.out_void_1 post) ∧
      (∀ out, StringGet.Call cfg (.expr post cx (F.spec_object_get_2 l key) out) ↔
        out.val = normalOut post.val (.val (.primitive x))) ∧
      (∀ call : Calls BoxedBrand.State,
        let world := StringExotic.heap p.text
        (∀ outcome, Objects.Set call world freshId (.string word) (.primitive x)
          (.object freshId) 3 outcome ↔ outcome = (.normal true,p.after)) ∧
        strictSet call world freshId (.string word) (.primitive x) (.object freshId) 3 =
          some (.normal (.primitive x),p.after))

theorem StringAdd.assignment (f : StringAdd.Frame cfg cx mode p post l)
    (set : p.write = some (word,x)) :
    StringAdd.Writes f word x := by
  have prior := StringAdd.frame_iff.mp f
  obtain ⟨name,absent,postEq⟩ := StringDefine.update prior set
  have licensed := StringDefine.available (prior.changed word x set).2.1
  have heap := StringGet.allocate f.valid f.size
  refine ⟨name,?_,?_,?_,?_⟩
  · intro out
    simp only [f.pointer,postEq,StringAdd.run_iff heap rfl name licensed,absent,true_and]
  · intro out
    simp only [f.pointer,postEq,StringAdd.agreement heap rfl name licensed absent,
      StringAdd.run_iff heap rfl name licensed,absent,true_and]
  · intro out
    simp only [f.pointer,postEq]
    exact (StringAdd.after heap name x cfg cx).2 out
  · intro call
    exact ⟨(StringDefine.set_all prior set call).1,(StringDefine.set_all prior set call).2.1⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAdd.frame_iff
#print axioms JsProof.JSCert.Source.StringAdd.both
#print axioms JsProof.JSCert.Source.StringAdd.unique
#print axioms JsProof.JSCert.Source.StringAdd.assignment
