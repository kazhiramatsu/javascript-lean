import Test262BufferLimit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.BufferLimit.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open JsProof.Objects.Buffers.Build

def first := "7*1125899906842624"
def second := "9007199254740992 - 1"
def probe (name value : String) :=
  "assert.throws(RangeError,function(){new " ++ name ++ "(" ++ value ++ ");},'size');"
def option (x : String) := "0,{maxByteLength:" ++ x ++ "}"
def plain (v : String) := probe "ArrayBuffer" v
def shared (v : String) := probe "SharedArrayBuffer" v
def parsed (s : String) : Option Program := do
  let .ok ts := lex s | none
  parse ts

example : parsed (plain first ++ plain second) = some ⟨false,false⟩ := by kernel_rfl
example : parsed (shared first ++ shared second) = some ⟨true,false⟩ := by kernel_rfl
example : parsed (plain (option first) ++ plain (option second)) =
    some ⟨false,true⟩ := by kernel_rfl
example : parsed (shared (option first) ++ shared (option second)) =
    some ⟨true,true⟩ := by kernel_rfl

example : check ⟨true,true⟩ = true := by kernel_rfl
example : check ⟨false,false⟩ = true := by kernel_rfl
example : check ⟨true,false⟩ = true := by kernel_rfl
example : check ⟨false,true⟩ = true := by kernel_rfl
example : need ample ⟨false,true⟩ .largest = some true := by kernel_rfl
example : need small ⟨true,false⟩ .largest = some false := by kernel_rfl
example : need bounded ⟨false,true⟩ .largest = none := by kernel_rfl
example : need (Capacity.limit (7 * 2^50)).host ⟨true,true⟩ .seven = some true := by kernel_rfl
example : need (Capacity.limit (7 * 2^50)).host ⟨true,true⟩ .largest = some false := by kernel_rfl
example (p : Program) : Counter p ample := (contrast p (checked p)).admitted
example (p : Program) : BufferBuild.Checked small p.tests (Output p) := (contrast p (checked p)).limited

def denyLengthMetadata : Capacity := ⟨fun shared n => !(shared && n == 8),fun _ => true⟩
example : need denyLengthMetadata.host ⟨true,true⟩ .seven = some false := by kernel_rfl
example : need denyLengthMetadata.host ⟨true,false⟩ .seven = some true := by kernel_rfl
example : need denyLengthMetadata.host ⟨false,true⟩ .seven = some true := by kernel_rfl
def noCapacity : Capacity := ⟨fun _ _ => true,fun _ => false⟩
example : need noCapacity.host ⟨true,true⟩ .largest = some true := by kernel_rfl
example : need noCapacity.host ⟨false,true⟩ .largest = some false := by kernel_rfl
example : resources true 0 (some 100) = [.bytes true 100,.bytes true 8] := by kernel_rfl
example : resources false 0 (some 100) = [.bytes false 0,.feasible 100] := by kernel_rfl

#guard (parsed (plain first)).isNone
#guard (parsed (plain first ++ shared second)).isNone
#guard (parsed (plain first ++ plain (option second))).isNone
#guard (parsed (plain first ++ plain first)).isNone
#guard (parsed (plain first ++ plain "9007199254740992")).isNone
#guard (parsed (plain first ++ plain "9007199254740992 - 2")).isNone
#guard (parsed (plain first ++ plain "9007199254740992n - 1")).isNone
#guard (parsed (plain "7*1125899906842625" ++ plain second)).isNone
#guard (parsed (plain "7*1125899906842624,{}" ++ plain second)).isNone
#guard (parsed (plain first ++ plain second ++ "f();")).isNone
#guard (parsed ("assert.throws(TypeError,function(){new ArrayBuffer(" ++
  first ++ ");});" ++ plain second)).isNone


end JsProof.Test262.BufferLimit.Tests

#print axioms JsProof.Test262.BufferLimit.Amount
#print axioms JsProof.Test262.BufferLimit.Amount.value
#print axioms JsProof.Test262.BufferLimit.Amount.evaluate
#print axioms JsProof.Test262.BufferLimit.Amount.exact
#print axioms JsProof.Test262.BufferLimit.Amount.index
#print axioms JsProof.Test262.BufferLimit.Program
#print axioms JsProof.Test262.BufferLimit.Program.length
#print axioms JsProof.Test262.BufferLimit.Program.limit
#print axioms JsProof.Test262.BufferLimit.Program.request
#print axioms JsProof.Test262.BufferLimit.Program.case
#print axioms JsProof.Test262.BufferLimit.Program.tests
#print axioms JsProof.Test262.BufferLimit.before
#print axioms JsProof.Test262.BufferLimit.reached
#print axioms JsProof.Test262.BufferLimit.instanceSlots
#print axioms JsProof.Test262.BufferLimit.fresh
#print axioms JsProof.Test262.BufferLimit.room
#print axioms JsProof.Test262.BufferLimit.well_sized
#print axioms JsProof.Test262.BufferLimit.number_index
#print axioms JsProof.Test262.BufferLimit.intermediate
#print axioms JsProof.Test262.BufferLimit.length_ok
#print axioms JsProof.Test262.BufferLimit.limit_ok
#print axioms JsProof.Test262.BufferLimit.before_host
#print axioms JsProof.Test262.BufferLimit.response
#print axioms JsProof.Test262.BufferLimit.order
#print axioms JsProof.Test262.BufferLimit.need
#print axioms JsProof.Test262.BufferLimit.refused
#print axioms JsProof.Test262.BufferLimit.assertion_iff
#print axioms JsProof.Test262.BufferLimit.Output
#print axioms JsProof.Test262.BufferLimit.Necessary
#print axioms JsProof.Test262.BufferLimit.pass_iff
#print axioms JsProof.Test262.BufferLimit.success_iff
#print axioms JsProof.Test262.BufferLimit.unknown
#print axioms JsProof.Test262.BufferLimit.Capacity
#print axioms JsProof.Test262.BufferLimit.Resource
#print axioms JsProof.Test262.BufferLimit.resources
#print axioms JsProof.Test262.BufferLimit.Capacity.allows
#print axioms JsProof.Test262.BufferLimit.Capacity.host
#print axioms JsProof.Test262.BufferLimit.Capacity.limit
#print axioms JsProof.Test262.BufferLimit.Capacity.accepts
#print axioms JsProof.Test262.BufferLimit.Capacity.threshold
#print axioms JsProof.Test262.BufferLimit.Capacity.caught_iff
#print axioms JsProof.Test262.BufferLimit.lex
#print axioms JsProof.Test262.BufferLimit.expression
#print axioms JsProof.Test262.BufferLimit.assertion
#print axioms JsProof.Test262.BufferLimit.parse
#print axioms JsProof.Test262.BufferLimit.split
#print axioms JsProof.Test262.BufferLimit.small
#print axioms JsProof.Test262.BufferLimit.ample
#print axioms JsProof.Test262.BufferLimit.check
#print axioms JsProof.Test262.BufferLimit.checked
#print axioms JsProof.Test262.BufferLimit.Counter
#print axioms JsProof.Test262.BufferLimit.counter
#print axioms JsProof.Test262.BufferLimit.Contrast
#print axioms JsProof.Test262.BufferLimit.contrast
#print axioms JsProof.Test262.BufferLimit.Diagnostic
#print axioms JsProof.Test262.BufferLimit.diagnostic
#print axioms JsProof.Test262.BufferLimit.Diagnostic.replay
#print axioms JsProof.Test262.BufferLimit.Diagnostic.not_portable
