import JSourceDefineFrame

/-! Recover all the conditions for the ordinary Set call from the
    typed allocation and assignment. Conversely, construct these steps
    at exactly the receiver and post-state fixed by the read replay. -/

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


theorem StringDefine.receiver (valid : Text.Valid p.text)
    (size : p.text.length ≤ Arrays.maxLength) : (Receiver.string p.text).valid = true := by
  change decide (p.text.length ≤ 4294967295 ∧ p.text.all (fun u => u < 65536)) = true
  exact decide_eq_true ⟨size,(StringReplay.valid_iff _).mpr valid⟩

theorem StringDefine.ready (f : StringDefine.Frame cfg cx mode p st l) :
    p.ready = true ∧ StringGet.ValidWrite p := by
  have box := StringDefine.receiver (p:=p) f.valid f.size
  refine ⟨?_,fun k x h => (f.changed k x h).2.2.elim (fun name _ => name)⟩
  rw [Setup.ready,Bool.and_eq_true]
  refine ⟨box,?_⟩
  cases w : p.write with
  | none => rfl
  | some pair =>
    obtain ⟨k,x⟩ := pair
    obtain ⟨obj,licensed,_⟩ := f.changed k x w
    obtain ⟨_,absent,_⟩ := StringDefine.update f w
    have made := StringExotic.created box
    have miss : (Receiver.string p.text).node.own (.string k) = none :=
      (made.exotic _).trans absent
    let temp : Setup := ⟨true,p.text,none⟩
    have h := StringGet.search (p:=temp) (word:=k) made
      (fun _ => StringDefine.available licensed)
    rw [← StringGet.modern (p:=temp) made] at h
    change Objects.search (StringExotic.heap p.text) freshId (.string k) 3 =
      some (((Receiver.string p.text).node.own (.string k)).map (fun d => ⟨freshId,d⟩)) at h
    rw [miss] at h
    have scan : Objects.search (StringExotic.heap p.text) freshId (.string k) 3 = some none := h
    simp only [obj,licensed,miss,scan,decide_true,Bool.and_self]

theorem StringDefine.to_read (f : StringDefine.Frame cfg cx mode p st l) :
    StringGet.Frame cfg cx p st l := by
  obtain ⟨s,a,frame⟩ := (StringGet.frame_iff cfg cx).mpr (StringDefine.ready f)
  have eq : st = s := Subtype.ext ((StringDefine.layout f).contents.trans frame.heap.contents.symm)
  have ptr : l = a := f.pointer.trans frame.pointer.symm
  rw [eq,ptr]
  exact frame

theorem StringDefine.of_read (mode : Bool) (f : StringGet.Frame cfg cx p st l) :
    StringDefine.Frame cfg cx mode p st l := by
  refine ⟨f.made.valid,f.made.size,StringGet.invoked cfg cx f.made.valid,
    f.started,f.pointer,f.unchanged,?_⟩
  intro k x w
  obtain ⟨valid,miss,write⟩ := f.changed k x w
  have stored := f.stored
  rw [Setup.Stored,w] at stored
  obtain ⟨obj,licensed,_⟩ := stored
  refine ⟨obj,licensed,valid,?_⟩
  let heap := StringGet.allocate f.made.valid f.made.size
  have absent := (StringOwn.total heap.layout valid cfg cx none).mp miss
  have ok := (heap.layout.ready.set_iff valid (.fresh (.primitive x)) st).mp
    ((write st).mpr rfl)
  refine Eq.mpr (congrArg (fun ptr => StringDefine.Fresh cfg (StringBox.final f.made.valid) cx
    ptr (HeapReplay.key valid) (.primitive x) (StringDefine.throwing mode) st) f.pointer) ?_
  exact (StringDefine.fresh_iff heap rfl valid (StringDefine.clean mode)
    (StringDefine.available licensed)).mpr ⟨absent,ok⟩

theorem StringDefine.frame_iff :
    StringDefine.Frame cfg cx mode p st l ↔ StringGet.Frame cfg cx p st l :=
  ⟨StringDefine.to_read,StringDefine.of_read mode⟩

theorem StringDefine.exists_iff (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    (∃ st l, StringDefine.Frame cfg cx mode p st l) ↔ p.ready = true ∧ StringGet.ValidWrite p := by
  simp only [StringDefine.frame_iff,StringGet.frame_iff]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringDefine.receiver
#print axioms JsProof.JSCert.Source.StringDefine.ready
#print axioms JsProof.JSCert.Source.StringDefine.to_read
#print axioms JsProof.JSCert.Source.StringDefine.of_read
#print axioms JsProof.JSCert.Source.StringDefine.frame_iff
#print axioms JsProof.JSCert.Source.StringDefine.exists_iff
