import Test262BufferView
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.BufferView.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open JsProof.Objects.Buffers.Viewed

def parsed (s : String) : Option Program := do
  let .ok ts := lex s | none
  parse ts

def pass (s : String) (enabled : Bool := false) : Bool :=
  ((parsed s).map (approved enabled)).getD false

def same (arg expected : String) (alias : Bool := false) :=
  "assert.sameValue(" ++ (if alias then "" else "ArrayBuffer.") ++
    "isView(" ++ arg ++ ")," ++ expected ++ ");"

def data (off len extra expected : String) :=
  "var sample=new DataView(new ArrayBuffer(7)," ++ off ++ "," ++ len ++ ")" ++ extra ++ ";" ++
    same "sample" expected

example : pass (same "" "false" ++ same "DataView" "false") = true := by kernel_rfl
example : pass (same "null" "false" ++ same "undefined" "false" ++
    same "4" "false" ++ same "'s'" "false") = true := by kernel_rfl
example : pass (same "{}" "false" ++ same "[]" "false") = true := by kernel_rfl
example : pass (same "[]" "true") = false := by kernel_rfl
example : pass ("var sample=new ArrayBuffer(4);" ++ same "sample" "false") = true := by kernel_rfl
example : pass (data "7" "0" "" "true") = true := by kernel_rfl
example : pass (data "1" "6" ".buffer" "false") = true := by kernel_rfl
example : pass (data "2" "6" ".buffer" "false") = false := by kernel_rfl
example : pass (data "7" "0" "" "false") = false := by kernel_rfl
example : pass (data "0" "1" ".buffer" "true") = false := by kernel_rfl
example : pass ("class DV extends DataView{}var sample=new DV(new ArrayBuffer(0),0,0);" ++
    "assert(ArrayBuffer.isView(sample));") = true := by kernel_rfl
example : isView (dataSlots 0 0) (.object 6) [.object 1,.object 6] = false := by kernel_rfl
example : isView (dataSlots 0 0) .undef [.object 6,.object 1] = true := by kernel_rfl
example : isView (dataSlots 0 0) (.object 6) [] = false := by kernel_rfl
example : isView (typedSlots ⟨.int16,0,none⟩ .detached) .undef
    [TypedArrayStates.target] = true := by kernel_rfl

def introArgs := "testWithAllTypedArrayConstructors(function(ctor,makeCtorArg){"
def direct (extra expected : String) :=
  introArgs ++ "var sample=new ctor(makeCtorArg(0))" ++ extra ++ ";" ++
    same "sample" expected ++ "});"

def one (body : String) :=
  "testWithAllTypedArrayConstructors(function(ctor){" ++ body ++ "},null,['passthrough']);"
def derive (baseName : String) :=
  introArgs ++ "class TA extends " ++ baseName ++ "{}var sample=new TA(makeCtorArg(0));" ++
    "assert(ArrayBuffer.isView(sample));});"

def alias :=
  "var isView=ArrayBuffer.isView;" ++ introArgs ++
    "var sample=new ctor(makeCtorArg(0));" ++ same "sample" "true" true ++
    "});var dv=new DataView(new ArrayBuffer(5),2,1);" ++ same "dv" "true" true ++
    same "" "false" true ++ same "{}" "false" true

example : pass (one (same "ctor" "false")) true = true := by kernel_rfl
example : pass (direct "" "true") true = true := by kernel_rfl
example : pass (direct ".buffer" "false") true = true := by kernel_rfl
example : pass (derive "ctor") true = true := by kernel_rfl
example : pass alias true = true := by kernel_rfl
example : (parsed alias).map Program.count = some 99 := by kernel_rfl
example : (parsed (derive "ctor")).map Program.count = some 96 := by kernel_rfl
example : (parsed (one (same "ctor" "false"))).map Program.count = some 12 := by kernel_rfl
example : pass (direct ".buffer" "true") true = false := by kernel_rfl
example : pass (direct "" "false") true = false := by kernel_rfl
example : pass (one (same "ctor" "true")) true = false := by kernel_rfl
example : pass alias false = false := by kernel_rfl
example : pass (same "{}" "false") true = false := by kernel_rfl

#guard (parsed (derive "DataView")).isNone
#guard (parsed (direct ".byteLength" "false")).isNone
#guard (parsed (one (same "Object" "false"))).isNone
#guard (parsed (alias ++ "alert(1);")).isNone
#guard (parsed (direct "" "true" ++ "alert(1);")).isNone
#guard (parsed (same "x" "false")).isNone
#guard (parsed (same "" "false" true)).isNone
#guard (parsed (same "0" "0")).isNone
#guard (parsed (data "0" "2" ".viewedArrayBuffer" "false")).isNone
#guard (parsed ("class DV extends DataView{}" ++ data "0" "0" "" "true")).isNone
#guard (parsed (introArgs ++ "var sample=new ctor(makeCtorArg(1));" ++
    same "sample" "true" ++ "});")).isNone


end JsProof.Test262.BufferView.Tests

#print axioms JsProof.Objects.Buffers.Viewed.Slots
#print axioms JsProof.Objects.Buffers.Viewed.isView
#print axioms JsProof.Objects.Buffers.Viewed.HasView
#print axioms JsProof.Objects.Buffers.Viewed.isView_iff
#print axioms JsProof.Objects.Buffers.Viewed.ignored_this
#print axioms JsProof.Objects.Buffers.Viewed.ignored_rest
#print axioms JsProof.Objects.Buffers.Viewed.absent
#print axioms JsProof.Objects.Buffers.Viewed.no_slots
#print axioms JsProof.Objects.Buffers.Viewed.primitive
#print axioms JsProof.Objects.Buffers.Viewed.symbol
#print axioms JsProof.Objects.Buffers.Viewed.independent_of_get
#print axioms JsProof.Objects.Buffers.Viewed.viewBuffer
#print axioms JsProof.Objects.Buffers.Viewed.data_getter
#print axioms JsProof.Objects.Buffers.Viewed.data_view
#print axioms JsProof.Objects.Buffers.Viewed.typed_view
#print axioms JsProof.Test262.BufferView.key
#print axioms JsProof.Test262.BufferView.home
#print axioms JsProof.Test262.BufferView.tag
#print axioms JsProof.Test262.BufferView.dataSlot
#print axioms JsProof.Test262.BufferView.dataSlots
#print axioms JsProof.Test262.BufferView.realm
#print axioms JsProof.Test262.BufferView.readBuffer
#print axioms JsProof.Test262.BufferView.Inherits
#print axioms JsProof.Test262.BufferView.inherits
#print axioms JsProof.Test262.BufferView.data_access
#print axioms JsProof.Test262.BufferView.Data
#print axioms JsProof.Test262.BufferView.Data.slots
#print axioms JsProof.Test262.BufferView.Data.slot
#print axioms JsProof.Test262.BufferView.Data.argument
#print axioms JsProof.Test262.BufferView.Data.ready
#print axioms JsProof.Test262.BufferView.Data.argument_iff
#print axioms JsProof.Test262.BufferView.Data.created
#print axioms JsProof.Test262.BufferView.Data.result
#print axioms JsProof.Test262.BufferView.Argument
#print axioms JsProof.Test262.BufferView.receiver
#print axioms JsProof.Test262.BufferView.evaluate
#print axioms JsProof.Test262.BufferView.detached_call
#print axioms JsProof.Test262.BufferView.flags
#print axioms JsProof.Test262.BufferView.constructors
#print axioms JsProof.Test262.BufferView.input
#print axioms JsProof.Test262.BufferView.Mode
#print axioms JsProof.Test262.BufferView.Mode.sources
#print axioms JsProof.Test262.BufferView.Mode.selected
#print axioms JsProof.Test262.BufferView.Mode.answer
#print axioms JsProof.Test262.BufferView.underlying
#print axioms JsProof.Test262.BufferView.typedSlots
#print axioms JsProof.Test262.BufferView.backingRead
#print axioms JsProof.Test262.BufferView.read_backing
#print axioms JsProof.Test262.BufferView.typed
#print axioms JsProof.Test262.BufferView.typed_result
#print axioms JsProof.Test262.BufferView.even_detached
#print axioms JsProof.Test262.BufferView.Prepared
#print axioms JsProof.Test262.BufferView.prepared
#print axioms JsProof.Test262.BufferView.Batch
#print axioms JsProof.Test262.BufferView.Batch.probes
#print axioms JsProof.Test262.BufferView.profile_size
#print axioms JsProof.Test262.BufferView.Iterates
#print axioms JsProof.Test262.BufferView.iterates_iff
#print axioms JsProof.Test262.BufferView.Batch.Executed
#print axioms JsProof.Test262.BufferView.first_factory
#print axioms JsProof.Test262.BufferView.batch_iff
#print axioms JsProof.Test262.BufferView.Probe
#print axioms JsProof.Test262.BufferView.Program
#print axioms JsProof.Test262.BufferView.Program.typed
#print axioms JsProof.Test262.BufferView.Program.alias
#print axioms JsProof.Test262.BufferView.observed
#print axioms JsProof.Test262.BufferView.continues
#print axioms JsProof.Test262.BufferView.continues_iff
#print axioms JsProof.Test262.BufferView.Probe.passes
#print axioms JsProof.Test262.BufferView.Checked
#print axioms JsProof.Test262.BufferView.checked_iff
#print axioms JsProof.Test262.BufferView.Program.count
#print axioms JsProof.Test262.BufferView.run
#print axioms JsProof.Test262.BufferView.Runs
#print axioms JsProof.Test262.BufferView.run_iff
#print axioms JsProof.Test262.BufferView.lex
#print axioms JsProof.Test262.BufferView.Read.callee
#print axioms JsProof.Test262.BufferView.Read.probe
#print axioms JsProof.Test262.BufferView.Read.arg
#print axioms JsProof.Test262.BufferView.Read.simple
#print axioms JsProof.Test262.BufferView.Read.series
#print axioms JsProof.Test262.BufferView.Read.buffer
#print axioms JsProof.Test262.BufferView.Read.data
#print axioms JsProof.Test262.BufferView.Read.declaration
#print axioms JsProof.Test262.BufferView.Read.ordinary
#print axioms JsProof.Test262.BufferView.Read.batch
#print axioms JsProof.Test262.BufferView.Read.typed
#print axioms JsProof.Test262.BufferView.parse
#print axioms JsProof.Test262.BufferView.succeeds
#print axioms JsProof.Test262.BufferView.check
#print axioms JsProof.Test262.BufferView.Effects
#print axioms JsProof.Test262.BufferView.succeeds_iff
#print axioms JsProof.Test262.BufferView.check_iff
#print axioms JsProof.Test262.BufferView.Pass
#print axioms JsProof.Test262.BufferView.pass_both
#print axioms JsProof.Test262.BufferView.pass_sloppy
#print axioms JsProof.Test262.BufferView.pass_strict
#print axioms JsProof.Test262.BufferView.replay
#print axioms JsProof.Test262.BufferView.Runs.uniform
#print axioms JsProof.Test262.BufferView.approved
#print axioms JsProof.Test262.BufferView.Verified
#print axioms JsProof.Test262.BufferView.verified
#print axioms JsProof.Test262.BufferView.Verified.replay
