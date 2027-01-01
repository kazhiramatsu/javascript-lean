import JSourceRejectDifference
import JSourceDefineSource
import JSourceReadScript

/-! A setup-only interpretation of a parsed write to a frozen field.
    In strict code execution leaves the program at the write. In
    non-strict code the later assertions are outside this judgment.
    Neither path belongs to the profile for successful setup writes. -/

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


variable {old : Descriptor}

structure StringReject.Attempt (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool)
    (p : Setup) (word : Text) (x : Datum) (out : E .t_out) : Prop where
  construct : p.construct = true
  assignment : p.write = some (word,x)
  valid : Text.Valid p.text
  size : p.text.length ≤ Arrays.maxLength
  name : Text.Valid word
  invoked : Typed.Derives cfg (StringGet.entry p valid cx) ∧
    Execution.Derives cfg (StringGet.entry p valid cx)
  started : StringGet.Starts cfg cx p valid
  defined : StringDefine.Run cfg (StringBox.final valid) cx (StringBox.pointer valid)
    (HeapReplay.key name) (.primitive x) (StringDefine.throwing mode) out

theorem StringReject.setup (valid : Text.Valid p.text) (size : p.text.length ≤ Arrays.maxLength)
    (construct : p.construct = true) (assignment : p.write = some (word,x))
    (name : Text.Valid word)
    (hit : StringIndex.own p.text (StringIndex.base (some 70) p.text) (.string word) = some old)
    (call : Calls BoxedBrand.State) :
    StringReject.Attempt cfg cx mode p word x out ↔
      StringReject.observed mode call p.text word (.primitive x) out.val (StringBox.final valid) := by
  constructor
  · intro act
    exact (StringReject.compare valid size name hit call).mp act.defined
  · intro result
    exact ⟨construct,assignment,valid,size,name,StringGet.invoked cfg cx valid,
      StringGet.starts cfg cx valid,(StringReject.compare valid size name hit call).mpr result⟩

theorem StringReject.outside (cfg : Input) (cx : E .t_execution_ctx) (mode helpers : Bool)
    (assignment : program.setup.write = some (word,x))
    (hit : StringIndex.own program.setup.text (StringIndex.base (some 70) program.setup.text)
      (.string word) = some old) :
    ¬ StringDefine.Verified cfg cx mode helpers program := by
  rintro ⟨_,_,_,_,frame,_⟩
  obtain ⟨_,absent,_⟩ := StringDefine.update frame assignment
  cases absent.symm.trans hit

theorem StringReject.script {ts : Lex.Tokens} {a b effective : String}
    (cfg : Input) (cx : E .t_execution_ctx)
    (lex : LexedWith (DataViewNumericScan.lexCut a b) mode effective ts)
    (read : StringExotic.parse ts = some program)
    (construct : program.setup.construct = true)
    (assignment : program.setup.write = some (word,x))
    (valid : Text.Valid program.setup.text) (size : program.setup.text.length ≤ Arrays.maxLength)
    (hit : StringIndex.own program.setup.text (StringIndex.base (some 70) program.setup.text)
      (.string word) = some old) :
    (∀ helpers, ¬ StringExotic.Verified helpers program) ∧
    ∃ out, StringReject.Attempt cfg cx mode program.setup word x out ∧
      (∀ call, StringReject.observed mode call program.setup.text word
        (.primitive x) out.val (StringBox.final valid)) ∧
      (∀ other, StringReject.Attempt cfg cx mode program.setup word x other → other = out) := by
  have name := StringGet.valid_source lex read word x assignment
  obtain ⟨out,run,same,one⟩ := StringReject.complete valid size name hit mode (.primitive x) cfg cx
  exact ⟨fun helper checked => StringReject.outside cfg cx mode helper assignment hit
      ((StringDefine.actual cfg cx lex read).mpr checked),
    out,⟨construct,assignment,valid,size,name,StringGet.invoked cfg cx valid,
      StringGet.starts cfg cx valid,run⟩,same,fun other act => one other act.defined⟩

theorem StringReject.bound {left right : String}
    (parsed : StringGet.parseCut left right = some program) (mode : Bool) :
    ∃ ts, LexedWith (DataViewNumericScan.lexCut left right) mode
      (JsProof.Test262.script mode (left ++ right)) ts ∧
      StringExotic.parse ts = some program := by
  rw [StringGet.parseCut] at parsed
  split at parsed
  · rename_i ts scanned
    exact ⟨ts,⟨"",_,by rw [String.empty_append],rfl,scanned⟩,parsed⟩
  · cases parsed

theorem StringReject.cut {left right : String}
    (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool)
    (read : StringGet.parseCut left right = some program)
    (construct : program.setup.construct = true)
    (assignment : program.setup.write = some (word,x))
    (valid : Text.Valid program.setup.text) (size : program.setup.text.length ≤ Arrays.maxLength)
    (hit : StringIndex.own program.setup.text (StringIndex.base (some 70) program.setup.text)
      (.string word) = some old) :
    (∀ helpers, ¬ StringExotic.Verified helpers program) ∧
    ∃ out, StringReject.Attempt cfg cx mode program.setup word x out ∧
      (∀ call, StringReject.observed mode call program.setup.text word
        (.primitive x) out.val (StringBox.final valid)) ∧
      (∀ other, StringReject.Attempt cfg cx mode program.setup word x other → other = out) := by
  obtain ⟨_,lex,parse⟩ := StringReject.bound read mode
  exact StringReject.script cfg cx lex parse construct assignment valid size hit

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringReject.setup
#print axioms JsProof.JSCert.Source.StringReject.outside
#print axioms JsProof.JSCert.Source.StringReject.script
#print axioms JsProof.JSCert.Source.StringReject.bound
#print axioms JsProof.JSCert.Source.StringReject.cut
