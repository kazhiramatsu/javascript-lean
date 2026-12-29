import Test262BufferSpecies
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.BufferSpecies.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open JsProof.Objects.Buffers.Slice

def parsed (s : String) : Option Program := do
  let .ok ts := lex s | none
  parse ts

def pass (s : String) : Bool := ((parsed s).map check).getD false

def create := "var arrayBuffer=new ArrayBuffer(5);"
def shared := "var arrayBuffer=new SharedArrayBuffer(5);"
def ext := "var speciesConstructor={};"
def assign := "speciesConstructor[Symbol.species]="
def install := "arrayBuffer.constructor=speciesConstructor;"
def selected := "var result=arrayBuffer.slice();"
def getter := "assert.sameValue(Object.getPrototypeOf(result),ArrayBuffer.prototype);"
def action := "assert.throws(TypeError,function(){arrayBuffer.slice();});"
def helper := "function callSlice(){arrayBuffer.slice();}"
def caught := "assert.throws(TypeError,callSlice);"

def call (val : String) (result : String := action) (use : String := create) : String :=
  ext ++ assign ++ "function(length){return " ++ val ++ ";};" ++ use ++ install ++ result

def pair := create ++ helper ++ "arrayBuffer.constructor=1;" ++ caught ++
    "arrayBuffer.constructor=null;" ++ caught
def returned (s : String) : Option (List Slice.Result) := do
  let p ← parsed s
  return (← run true p).1

example : returned pair = some [.selectionError,.selectionError] := by kernel_rfl
example : pass (create ++ "arrayBuffer.constructor=undefined;" ++ selected ++ getter) = true :=
  by kernel_rfl
example : pass (ext ++ assign ++ "null;" ++ create ++ install ++ selected ++ getter) = true :=
  by kernel_rfl
example : pass (ext ++ shared ++ install ++ helper ++ assign ++ "{};" ++ caught ++
    assign ++ "Function.prototype;" ++ caught) = true := by kernel_rfl
example : returned (call "arrayBuffer") =
    some [.constructed 4 (Slice.source false 5) (.refuse .sameObject)] := by kernel_rfl
example : returned (call "arrayBuffer" action shared) =
    some [.constructed 4 (Slice.source true 5) (.refuse .sameData)] := by kernel_rfl
example : pass (call "{}") = true := by kernel_rfl
example : pass (call "new ArrayBuffer(3)") = true := by kernel_rfl
example : pass (call "new ArrayBuffer(9)" (selected ++
    "assert.sameValue(result.byteLength,9);")) = true := by kernel_rfl
example : pass ("var resultBuffer;" ++ call "resultBuffer=new SharedArrayBuffer(length)"
    (selected ++ "assert.sameValue(result,resultBuffer);") shared) = true := by kernel_rfl
example : post true ⟨1,1⟩ ⟨8,10,some (.shared 9 none)⟩ ⟨17,10,some (.shared 5 none)⟩ =
    .refuse .sameData := by kernel_rfl
example : post false ⟨1,6⟩ ⟨8,10,some (.array 4 (some 10))⟩ ⟨9,11,some (.array 8 none)⟩ =
    .ready 3 := by kernel_rfl
example : post false ⟨1,6⟩ ⟨8,10,some (.detached (some 10))⟩ ⟨9,11,some (.array 8 none)⟩ =
    .refuse .detachedSource := by kernel_rfl
example : post false ⟨1,6⟩ ⟨8,10,some (.detached (some 10))⟩ ⟨9,11,some (.array 5 none)⟩ =
    .refuse .short := by kernel_rfl
example : post true ⟨0,0⟩ ⟨3,4,some (.shared 0 none)⟩ ⟨8,10,some (.array 0 none)⟩ =
    .refuse .wrongKind := by kernel_rfl
example : startGate false (some (.detached none)) = some .detached := by kernel_rfl
example : pass (call "new SharedArrayBuffer(5)" action shared) = false := by kernel_rfl
example : pass (call "new ArrayBuffer(7)" (selected ++
    "assert.sameValue(result.byteLength,5);")) = false := by kernel_rfl
example : pass (call "new ArrayBuffer(5)") = false := by kernel_rfl
example : pass (ext ++ assign ++ "null;" ++ create ++ install ++ action) = false := by kernel_rfl
example : pass (create ++ "arrayBuffer.constructor=null;" ++ selected ++ getter) = false :=
  by kernel_rfl
#guard (parsed (call "/*\n*/ arrayBuffer")).isNone
#guard (parsed (call "new ArrayBuffer(length+1)")).isNone
#guard (parsed (call "new SharedArrayBuffer(1)")).isNone
#guard (parsed (call "new ArrayBuffer(65537)")).isNone
#guard (parsed (call "arrayBuffer;alert()")).isNone
#guard (parsed (call "arrayBuffer" (selected ++ "assert.sameValue(result,resultBuffer);"))).isNone
#guard (parsed (ext ++ assign ++ "x;" ++ create ++ install ++ action)).isNone
#guard (parsed (pair ++ "callSlice();")).isNone
#guard (parsed (create ++ helper ++ "arrayBuffer.constructor=true;")).isNone
#guard (parsed (pair ++ "arrayBuffer.constructor=Symbol();" ++ caught ++
    "arrayBuffer.constructor=Symbol();" ++ caught)).isNone
#guard !pass (pair ++ "arrayBuffer.constructor=undefined;" ++ caught)
#guard !pass (ext ++ assign ++ "undefined;" ++ shared ++ install ++ selected ++ getter)


end JsProof.Test262.BufferSpecies.Tests

#print axioms JsProof.Objects.Buffers.Slice.Window
#print axioms JsProof.Objects.Buffers.Slice.interval
#print axioms JsProof.Objects.Buffers.Slice.bounded
#print axioms JsProof.Objects.Buffers.Slice.complete
#print axioms JsProof.Objects.Buffers.Slice.Error
#print axioms JsProof.Objects.Buffers.Slice.Decision
#print axioms JsProof.Objects.Buffers.Slice.Block
#print axioms JsProof.Objects.Buffers.Slice.active
#print axioms JsProof.Objects.Buffers.Slice.startGate
#print axioms JsProof.Objects.Buffers.Slice.post
#print axioms JsProof.Objects.Buffers.Slice.same_shared
#print axioms JsProof.Objects.Buffers.Slice.same_unshared
#print axioms JsProof.Objects.Buffers.Slice.shrunk
#print axioms JsProof.Objects.Buffers.Slice.copy
#print axioms JsProof.Objects.Buffers.Slice.Copied
#print axioms JsProof.Objects.Buffers.Slice.copied
#print axioms JsProof.Objects.Buffers.Slice.Copied.unique
#print axioms JsProof.Objects.Buffers.Slice.Store
#print axioms JsProof.Objects.Buffers.Slice.initial
#print axioms JsProof.Objects.Buffers.Slice.getter
#print axioms JsProof.Objects.Buffers.Slice.ops
#print axioms JsProof.Objects.Buffers.Slice.pristine
#print axioms JsProof.Objects.Buffers.Slice.Place
#print axioms JsProof.Objects.Buffers.Slice.Place.base
#print axioms JsProof.Objects.Buffers.Slice.Place.key
#print axioms JsProof.Objects.Buffers.Slice.put
#print axioms JsProof.Objects.Buffers.Slice.Wrote
#print axioms JsProof.Objects.Buffers.Slice.put_iff
#print axioms JsProof.Objects.Buffers.Slice.Body
#print axioms JsProof.Objects.Buffers.Slice.fixed
#print axioms JsProof.Objects.Buffers.Slice.source
#print axioms JsProof.Objects.Buffers.Slice.allocate
#print axioms JsProof.Objects.Buffers.Slice.construct
#print axioms JsProof.Objects.Buffers.Slice.saved
#print axioms JsProof.Objects.Buffers.Slice.Result
#print axioms JsProof.Objects.Buffers.Slice.invoke
#print axioms JsProof.Objects.Buffers.Slice.Invoked
#print axioms JsProof.Objects.Buffers.Slice.invoke_iff
#print axioms JsProof.Objects.Buffers.Slice.allocated
#print axioms JsProof.Objects.Buffers.Slice.default_result
#print axioms JsProof.Test262.BufferSpecies.Expect
#print axioms JsProof.Test262.BufferSpecies.Action
#print axioms JsProof.Test262.BufferSpecies.Program
#print axioms JsProof.Test262.BufferSpecies.Program.window
#print axioms JsProof.Test262.BufferSpecies.accepts
#print axioms JsProof.Test262.BufferSpecies.execute
#print axioms JsProof.Test262.BufferSpecies.Steps
#print axioms JsProof.Test262.BufferSpecies.execute_iff
#print axioms JsProof.Test262.BufferSpecies.run
#print axioms JsProof.Test262.BufferSpecies.Runs
#print axioms JsProof.Test262.BufferSpecies.run_iff
#print axioms JsProof.Test262.BufferSpecies.probes
#print axioms JsProof.Test262.BufferSpecies.Steps.count
#print axioms JsProof.Test262.BufferSpecies.Steps.stored
#print axioms JsProof.Test262.BufferSpecies.same_id
#print axioms JsProof.Test262.BufferSpecies.fresh
#print axioms JsProof.Test262.BufferSpecies.copied_invocation
#print axioms JsProof.Test262.BufferSpecies.bytes_zero
#print axioms JsProof.Test262.BufferSpecies.lex
#print axioms JsProof.Test262.BufferSpecies.Read.creation
#print axioms JsProof.Test262.BufferSpecies.Read.call
#print axioms JsProof.Test262.BufferSpecies.Read.check
#print axioms JsProof.Test262.BufferSpecies.Read.lhs
#print axioms JsProof.Test262.BufferSpecies.Read.link
#print axioms JsProof.Test262.BufferSpecies.Read.linked
#print axioms JsProof.Test262.BufferSpecies.Read.atom
#print axioms JsProof.Test262.BufferSpecies.Read.callSlice
#print axioms JsProof.Test262.BufferSpecies.Read.failure
#print axioms JsProof.Test262.BufferSpecies.Read.failures
#print axioms JsProof.Test262.BufferSpecies.Read.direct
#print axioms JsProof.Test262.BufferSpecies.Read.speciesObject
#print axioms JsProof.Test262.BufferSpecies.Read.repeatSpecies
#print axioms JsProof.Test262.BufferSpecies.Read.returnExpr
#print axioms JsProof.Test262.BufferSpecies.Read.property
#print axioms JsProof.Test262.BufferSpecies.Read.custom
#print axioms JsProof.Test262.BufferSpecies.parse
#print axioms JsProof.Test262.BufferSpecies.succeeds
#print axioms JsProof.Test262.BufferSpecies.check
#print axioms JsProof.Test262.BufferSpecies.Effects
#print axioms JsProof.Test262.BufferSpecies.succeeds_iff
#print axioms JsProof.Test262.BufferSpecies.check_iff
#print axioms JsProof.Test262.BufferSpecies.Pass
#print axioms JsProof.Test262.BufferSpecies.pass_both
#print axioms JsProof.Test262.BufferSpecies.pass_sloppy
#print axioms JsProof.Test262.BufferSpecies.pass_strict
#print axioms JsProof.Test262.BufferSpecies.replay
#print axioms JsProof.Test262.BufferSpecies.Pass.checked
