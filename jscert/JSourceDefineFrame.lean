import JSourceDefineBox

/-! Independent setup of a receiver and its optional assignment.
    Ownership, prototype traversal, dispatch, definition and the final
    state are checked by the typed relations. The matching source flag
    determines whether a failed write would request an exception. -/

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


def StringDefine.throwing (mode : Bool) : E .t_bool :=
  if mode then F.true_0 else F.false_0

theorem StringDefine.mode_eq (mode : Bool) : (StringDefine.throwing mode).val = flag mode := by
  cases mode
  · exact compute_eq (xs:=[]) r286 rfl rfl
  · exact compute_eq (xs:=[]) r996 rfl rfl

theorem StringDefine.clean (mode : Bool) : (StringDefine.throwing mode).val.ok = true := by
  rw [StringDefine.mode_eq]
  simp [flag,T.ok]

structure StringDefine.Frame (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) (p : Setup)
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
    ∃ name : Text.Valid k, StringDefine.Fresh cfg (StringBox.final valid) cx l
      (HeapReplay.key name) (.primitive x) (StringDefine.throwing mode) post

theorem StringDefine.available (licensed : DescriptorScripts.freshField word = true) :
    StringExotic.available word = true := by
  simp [StringExotic.available,licensed]

theorem StringDefine.update (f : StringDefine.Frame cfg cx mode p post l)
    (h : p.write = some (word,x)) :
    ∃ valid : Text.Valid word,
      StringIndex.own p.text (StringIndex.base (some 70) p.text) (.string word) = none ∧
      post = (StringGet.allocate f.valid f.size).layout.ready.put valid (.fresh (.primitive x)) := by
  obtain ⟨_,licensed,valid,write⟩ := f.changed word x h
  have picked := Eq.mp (congrArg (fun ptr => StringDefine.Fresh cfg (StringBox.final f.valid) cx ptr
    (HeapReplay.key valid) (.primitive x) (StringDefine.throwing mode) post) f.pointer) write
  exact ⟨valid,(StringDefine.fresh_iff (StringGet.allocate f.valid f.size) rfl valid
    (StringDefine.clean mode) (StringDefine.available licensed)).mp picked⟩

theorem StringDefine.layout (f : StringDefine.Frame cfg cx mode p post l) :
    StringGet.Heap post l (StringGet.table p) p.text := by
  rw [f.pointer,StringGet.table]
  cases w : p.write with
  | none =>
    refine Eq.mpr (congrArg (fun s => StringGet.Heap s (StringBox.pointer f.valid)
      (StringIndex.base (some 70) p.text) p.text) (f.unchanged w)) ?_
    exact StringGet.allocate f.valid f.size
  | some pair =>
    obtain ⟨k,x⟩ := pair
    obtain ⟨valid,_,eq⟩ := StringDefine.update f w
    refine Eq.mpr (congrArg (fun s => StringGet.Heap s (StringBox.pointer f.valid)
      ((StringIndex.base (some 70) p.text).put (.string k) (.fresh (.primitive x))) p.text) eq) ?_
    exact (StringGet.allocate f.valid f.size).put valid x true true true

theorem StringDefine.unique {cfg' : Input} {cx' : E .t_execution_ctx}
    {mode' : Bool} {other : E .t_object_loc}
    (a : StringDefine.Frame cfg cx mode p st l)
    (b : StringDefine.Frame cfg' cx' mode' p post other) : st = post ∧ l = other :=
  ⟨Subtype.ext ((StringDefine.layout a).contents.trans (StringDefine.layout b).contents.symm),
    a.pointer.trans b.pointer.symm⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringDefine.mode_eq
#print axioms JsProof.JSCert.Source.StringDefine.clean
#print axioms JsProof.JSCert.Source.StringDefine.available
#print axioms JsProof.JSCert.Source.StringDefine.update
#print axioms JsProof.JSCert.Source.StringDefine.layout
#print axioms JsProof.JSCert.Source.StringDefine.unique
