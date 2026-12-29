import Test262BufferMeta
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.BufferMeta.Tests

open JsProof.Values JsProof.Objects



def parsed (s : String) : Option Program := do
  let .ok ts := lex s | none
  parse ts
def accepts (enabled : Bool) (s : String) :=
  ((parsed s).map (approved enabled)).getD false

def query (k : String) := "Object.getOwnPropertyDescriptor(ArrayBuffer,Symbol." ++ k ++ ")"
def borrowScript (target : String) :=
  "var thisVal={};var accessor=" ++ query "species" ++
  ".get;assert.sameValue(accessor.call(" ++ target ++ "),thisVal);"
def flags (w e c : String) := "writable:" ++ w ++ ",enumerable:" ++ e ++ ",configurable:" ++ c
def ctorScript (name attrs : String) :=
  "assert.sameValue(ArrayBuffer.name,'" ++ name ++ "');verifyProperty(ArrayBuffer,'name',{" ++
  attrs ++ ",});"
def speciesScript (sym name attrs : String) :=
  "var descriptor=" ++ query sym ++ ";verifyProperty(descriptor.get,'name',{value:'" ++
  name ++ "'," ++ attrs ++ "});"
def attrs := flags "false" "false" "true"
def full := speciesScript "species" "get [Symbol.species]" attrs
def buffer := ctorScript "ArrayBuffer" attrs

example : accepts false (borrowScript "thisVal") = true := by kernel_rfl
example : accepts true (borrowScript "thisVal") = false := by kernel_rfl
example : accepts false buffer = false := by kernel_rfl
example : accepts true buffer = true := by kernel_rfl
example : accepts false full = false := by kernel_rfl
example : accepts true full = true := by kernel_rfl
example : accepts true (ctorScript "Array" attrs) = false := by kernel_rfl
example : accepts true (speciesScript "species" "[Symbol.species]" attrs) = false := by kernel_rfl
example : accepts true (ctorScript "ArrayBuffer" (flags "true" "false" "true")) = false := by kernel_rfl
example : accepts true (ctorScript "ArrayBuffer" (flags "false" "true" "true")) = false := by kernel_rfl
example : accepts true (ctorScript "ArrayBuffer" (flags "false" "false" "false")) = false := by kernel_rfl
example : dispatch (initial false) getter .undef = some (.undef,initial false) := by kernel_rfl
example : dispatch (initial false) getter (.object 0) =
    some (.object 0,initial false) := by kernel_rfl
example : dispatch (initial true) ctor (.object 0) = none := by kernel_rfl
example : descriptor (initial true) getter species = none := by kernel_rfl
example : descriptor (initial true) ctor (.symbol 0) = none := by kernel_rfl
example : (inspect (initial false) ctor ⟨none,false,false,true⟩).isSome = false := by kernel_rfl
def afterName : Option Bool := do
  let t ← inspect (initial true) ctor ⟨none,false,false,true⟩
  let node ← t.heap.node ctor
  return (node.own (GeneratorMeta.key "name")).isNone && (node.own species).isSome
example : afterName = some true := by kernel_rfl
#guard (parsed (borrowScript "accessor")).isNone
#guard (parsed (borrowScript "thisVal,0")).isNone
#guard (parsed (speciesScript "iterator" "get [Symbol.species]" attrs)).isNone
#guard (parsed (ctorScript "ArrayBuffer" (attrs ++ ",value:0"))).isNone
#guard (parsed (full ++ buffer)).isNone
#guard (parsed ("var Symbol={};" ++ full)).isNone
#guard (parsed (buffer ++ "alert(1);")).isNone


end JsProof.Test262.BufferMeta.Tests

#print axioms JsProof.Test262.BufferMeta.ctor
#print axioms JsProof.Test262.BufferMeta.getter
#print axioms JsProof.Test262.BufferMeta.method
#print axioms JsProof.Test262.BufferMeta.species
#print axioms JsProof.Test262.BufferMeta.initial
#print axioms JsProof.Test262.BufferMeta.invoke
#print axioms JsProof.Test262.BufferMeta.borrowed
#print axioms JsProof.Test262.BufferMeta.ordinary
#print axioms JsProof.Test262.BufferMeta.descriptor
#print axioms JsProof.Test262.BufferMeta.described
#print axioms JsProof.Test262.BufferMeta.accessor
#print axioms JsProof.Test262.BufferMeta.dispatch
#print axioms JsProof.Test262.BufferMeta.dispatched
#print axioms JsProof.Test262.BufferMeta.accessor_called
#print axioms JsProof.Test262.BufferMeta.Expected
#print axioms JsProof.Test262.BufferMeta.Expected.probe
#print axioms JsProof.Test262.BufferMeta.inspect
#print axioms JsProof.Test262.BufferMeta.Inspected
#print axioms JsProof.Test262.BufferMeta.inspect_iff
#print axioms JsProof.Test262.BufferMeta.Inspected.effects
#print axioms JsProof.Test262.BufferMeta.Program
#print axioms JsProof.Test262.BufferMeta.Program.helper
#print axioms JsProof.Test262.BufferMeta.Result
#print axioms JsProof.Test262.BufferMeta.withReceiver
#print axioms JsProof.Test262.BufferMeta.run
#print axioms JsProof.Test262.BufferMeta.Runs
#print axioms JsProof.Test262.BufferMeta.run_iff
#print axioms JsProof.Test262.BufferMeta.Runs.uniform
#print axioms JsProof.Test262.BufferMeta.fresh_borrow
#print axioms JsProof.Test262.BufferMeta.lex
#print axioms JsProof.Test262.BufferMeta.scanned
#print axioms JsProof.Test262.BufferMeta.Read.take
#print axioms JsProof.Test262.BufferMeta.Read.speciesLookup
#print axioms JsProof.Test262.BufferMeta.Read.borrow
#print axioms JsProof.Test262.BufferMeta.Read.boolean
#print axioms JsProof.Test262.BufferMeta.Read.helper
#print axioms JsProof.Test262.BufferMeta.Read.getterName
#print axioms JsProof.Test262.BufferMeta.Read.ctorName
#print axioms JsProof.Test262.BufferMeta.parse
#print axioms JsProof.Test262.BufferMeta.succeeds
#print axioms JsProof.Test262.BufferMeta.check
#print axioms JsProof.Test262.BufferMeta.Effects
#print axioms JsProof.Test262.BufferMeta.succeeds_iff
#print axioms JsProof.Test262.BufferMeta.check_iff
#print axioms JsProof.Test262.BufferMeta.approved
#print axioms JsProof.Test262.BufferMeta.Verified
#print axioms JsProof.Test262.BufferMeta.verified
#print axioms JsProof.Test262.BufferMeta.Verified.replay
