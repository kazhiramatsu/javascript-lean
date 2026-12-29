import Test262Reflexivity
import Test262ModulePayload

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4400000
namespace JsProof.Test262.ModulePayload.Control
open Modules (File)
open Objects.ImmutableBuffer

def self (attr expect : String) : File :=
  ⟨"./note.js","import note from './note.js' with {type:'" ++ attr ++
    "'};assert.sameValue(typeof note,'" ++ expect ++ "');"⟩

def namespaceExample (n : String) : List File :=
  [⟨"./view.js","import * as lib from './README' with { 'type':'text', };" ++
    "assert.sameValue(Object.getOwnPropertyNames(lib).length," ++ n ++ ");" ++
    "assert.sameValue(typeof lib.default,'string');"⟩,
   ⟨"./README","quote \" and backslash \\r\n日本語🙂\r\n"⟩]

def source (xs size mutable : String) :=
  "import a from './blob' with {type:'bytes'};" ++
  "assert(a instanceof Uint8Array);assert(a.buffer instanceof ArrayBuffer);" ++
  "assert.sameValue(a.length," ++ size ++ ");assert.sameValue(a.buffer.byteLength," ++ size ++ ");" ++
  "assert.sameValue(a.buffer.immutable," ++ mutable ++ ");" ++
  "assert.compareArray(Array.from(a),[" ++ xs ++ "]);" ++
  "assert.throws(TypeError,function(){a.buffer.resize(9);});" ++
  "assert.throws(TypeError,function(){a.buffer.transfer();});"

def binary (raw xs size flag : String) : List File :=
  [⟨"./read.mjs",source xs size flag⟩,⟨"./blob",raw⟩]

theorem same_file : Pass .text [self "text" "string"] := sound (by kernel_rfl)
theorem as_namespace : Pass .text (namespaceExample "1") := sound (by kernel_rfl)
theorem count_mismatch : check .text (namespaceExample "2") = false := by kernel_rfl
theorem different_tag : check .text [self "bytes" "string"] = false := by kernel_rfl
theorem object_is_wrong : check .text [self "text" "object"] = false := by kernel_rfl
theorem duplicate_input :
    check .text [self "text" "string",⟨"./note.js","mismatch"⟩] = false := by kernel_rfl
theorem raw_text : Values.Text.quoted '"' (protect (bytes "\\n\n🙂")) =
    some ([92,110,10,55357,56898],[]) := by kernel_rfl
theorem empty : Pass .bytes (binary "" "" "0" "true") := sound (by kernel_rfl)
theorem mixed_digits :
    Pass .bytes (binary "ff0009ab" "0xFF,0,0x9,// kept\n171," "4" "true") := sound (by kernel_rfl)
theorem bad_size : check .bytes (binary "00" "0" "2" "true") = false := by kernel_rfl
theorem not_immutable : check .bytes (binary "" "" "0" "false") = false := by kernel_rfl
theorem changed : check .bytes (binary "ff01" "0xff,0" "2" "true") = false := by kernel_rfl
theorem odd : check .bytes (binary "0" "0" "1" "true") = false := by kernel_rfl
theorem invalid : check .bytes (binary "gg" "0" "1" "true") = false := by kernel_rfl
theorem extra : check .bytes
    [⟨"./a.js",source "" "0" "true" ++ "a[0]=1;"⟩,⟨"./blob",""⟩] = false := by kernel_rfl
theorem wrong_graph : check .bytes
    [⟨"./a.js",source "" "0" "true"⟩,⟨"./other",""⟩] = false := by kernel_rfl
theorem no_text_execution : Pass .text
    [⟨"./a.js","import s from './a.json' with {type:'text'};assert.sameValue(typeof s,'string');"⟩,
      ⟨"./a.json","neither Javascript nor JSON ("⟩] := sound (by kernel_rfl)
theorem mutable_transfer : operate ⟨[0,255],false⟩ .transfer = .detached ⟨[0,255],false⟩ := rfl
theorem fixed_resize : operate ⟨[],false⟩ (.resize 0) = .typeError ⟨[],false⟩ := rfl

end JsProof.Test262.ModulePayload.Control

#print axioms JsProof.Objects.ImmutableBuffer.operation_iff
#print axioms JsProof.Objects.ImmutableBuffer.rejected_iff
#print axioms JsProof.Objects.ImmutableBuffer.outside
#print axioms JsProof.Objects.ImmutableBuffer.length
#print axioms JsProof.Objects.ImmutableBuffer.byte_read

#print axioms JsProof.Test262.ModulePayload.Hex.decoded
#print axioms JsProof.Test262.ModulePayload.Hex.Encodes.read_eq
#print axioms JsProof.Test262.ModulePayload.Hex.Encodes.unique
#print axioms JsProof.Test262.ModulePayload.Hex.Encodes.size
#print axioms JsProof.Test262.ModulePayload.Hex.Encodes.head
#print axioms JsProof.Test262.ModulePayload.Read.scanned
#print axioms JsProof.Test262.ModulePayload.Read.parsed
#print axioms JsProof.Test262.ModulePayload.Read.supplies
#print axioms JsProof.Test262.ModulePayload.Read.loaded
#print axioms JsProof.Test262.ModulePayload.Read.decoded
#print axioms JsProof.Test262.ModulePayload.Read.Reads.self
#print axioms JsProof.Test262.ModulePayload.separate
#print axioms JsProof.Test262.ModulePayload.single_export
#print axioms JsProof.Test262.ModulePayload.distinct
#print axioms JsProof.Test262.ModulePayload.typeof_text
#print axioms JsProof.Test262.ModulePayload.examined
#print axioms JsProof.Test262.ModulePayload.Examined.dimensions
#print axioms JsProof.Test262.ModulePayload.Examined.read
#print axioms JsProof.Test262.ModulePayload.observed
#print axioms JsProof.Test262.ModulePayload.sound
#print axioms JsProof.Test262.ModulePayload.Pass.same_url
#print axioms JsProof.Test262.ModulePayload.Verified.bytes
#print axioms JsProof.Test262.ModulePayload.Control.same_file
#print axioms JsProof.Test262.ModulePayload.Control.as_namespace
#print axioms JsProof.Test262.ModulePayload.Control.count_mismatch
#print axioms JsProof.Test262.ModulePayload.Control.different_tag
#print axioms JsProof.Test262.ModulePayload.Control.object_is_wrong
#print axioms JsProof.Test262.ModulePayload.Control.duplicate_input
#print axioms JsProof.Test262.ModulePayload.Control.raw_text
#print axioms JsProof.Test262.ModulePayload.Control.empty
#print axioms JsProof.Test262.ModulePayload.Control.mixed_digits
#print axioms JsProof.Test262.ModulePayload.Control.bad_size
#print axioms JsProof.Test262.ModulePayload.Control.not_immutable
#print axioms JsProof.Test262.ModulePayload.Control.changed
#print axioms JsProof.Test262.ModulePayload.Control.odd
#print axioms JsProof.Test262.ModulePayload.Control.invalid
#print axioms JsProof.Test262.ModulePayload.Control.extra
#print axioms JsProof.Test262.ModulePayload.Control.wrong_graph
#print axioms JsProof.Test262.ModulePayload.Control.no_text_execution
#print axioms JsProof.Test262.ModulePayload.Control.mutable_transfer
#print axioms JsProof.Test262.ModulePayload.Control.fixed_resize
