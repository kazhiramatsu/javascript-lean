import Test262BufferSlice
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.BufferSlice.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open JsProof.Objects.Buffers.Slice

def parsed (s : String) : Option Program := do
  let .ok ts := lex s | none
  parse ts

def pass (s : String) : Bool := ((parsed s).map check).getD false

def ordinary := "var arrayBuffer=new ArrayBuffer(7);"
def shared := "var arrayBuffer=new SharedArrayBuffer(12);var result;"
def test (args expected : String) :=
  "result=arrayBuffer.slice(" ++ args ++ ");assert.sameValue(result.byteLength," ++ expected ++ ");"
def one (args expected : String) := shared ++ test args expected
def named (x y expected : String) :=
  ordinary ++ "var start=" ++ x ++ ",end=" ++ y ++ ";var " ++ test "start,end" expected

example : pass (ordinary ++ "var " ++ test "" "7") = true := by kernel_rfl
example : pass (ordinary ++ "var start=2;var " ++ test "start" "5") = true := by kernel_rfl
example : pass (named "undefined" "undefined" "7") = true := by kernel_rfl
example : pass (named "-2" "0x100000000" "2") = true := by kernel_rfl
example : pass (named "0x100000000" "6" "0") = true := by kernel_rfl
example : pass (one "-Infinity,4.5" "4") = true := by kernel_rfl
example : pass (one "NaN,-4.5" "8") = true := by kernel_rfl
example : pass (one "0,NaN" "0") = true := by kernel_rfl
example : pass (one "4.5,+Infinity" "8") = true := by kernel_rfl
example : pass (one "4.5,+Infinity" "7") = false := by kernel_rfl
example : pass (one "-1,undefined" "0") = false := by kernel_rfl
example : pass (one "4,2" "0" ++ test "4,6" "2" ++ test "-4,-1" "3") = true := by kernel_rfl
example : pass (one "4,2" "0" ++ test "4,6" "3" ++ test "-4,-1" "3") = false := by kernel_rfl

def emptyAB := "const arrayBuffer=new ArrayBuffer(0);assert.notSameValue(" ++
  "arrayBuffer.slice(),arrayBuffer,'empty',);let " ++ test "0" "0" ++ test "-9,9" "0"
def emptySAB := "const sharedArrayBuffer=new SharedArrayBuffer(0);assert.notSameValue(" ++
  "sharedArrayBuffer.slice(),sharedArrayBuffer,'empty',);" ++
  "var result=sharedArrayBuffer.slice(3);assert.sameValue(result.byteLength,0);" ++
  "var result=sharedArrayBuffer.slice(3,4);assert.sameValue(result.byteLength,0,'msg',);"

example : pass emptyAB = true := by kernel_rfl
example : pass emptySAB = true := by kernel_rfl
example : pass ("assert(Object.isExtensible(ArrayBuffer.prototype.slice));") = true := by kernel_rfl

def borrowedCall (arg : String) := "assert.throws(TypeError,function(){" ++
  "SharedArrayBuffer.prototype.slice.call(" ++ arg ++ ");});"
def cross (name : String) := "assert.throws(TypeError,function(){var ab=new ArrayBuffer(0);" ++
  "SharedArrayBuffer.prototype.slice.call(" ++ name ++ ");});"
def primitive := borrowedCall "undefined" ++ borrowedCall "null" ++ borrowedCall "true" ++
  borrowedCall "''" ++ borrowedCall "Symbol()" ++ borrowedCall "1"

example : pass (borrowedCall "{}" ++ borrowedCall "[]") = true := by kernel_rfl
example : pass primitive = true := by kernel_rfl
example : pass (cross "ab") = true := by kernel_rfl
example : run false (.throws false [.buffer false 9]) = none := by kernel_rfl
example : run true (.throws true [.buffer true 1]) = none := by kernel_rfl

def hook (name msg n : String) :=
  "var " ++ name ++ "={valueOf:function(){log+='" ++ msg ++ "';return " ++ n ++ ";}};"
def order (n expected : String) :=
  ordinary ++ "var log='';" ++ hook "start" "a" n ++ hook "end" "b" "1" ++
  "arrayBuffer.slice(start,end);assert.sameValue(log,'" ++ expected ++ "');"

example : pass (order "5" "ab") = true := by kernel_rfl
example : pass (order "5" "ba") = false := by kernel_rfl
example : plan 7 (.pair (some (.ofNat 2)) (some (.ofInt (-10)))) =
    some (⟨2,0⟩,[]) := by kernel_rfl
example : plan 7 (.pair (some (.ofNat 2)) (some (.ofInt (-1)))) =
    some (⟨2,4⟩,[]) := by kernel_rfl
example : plan 7 (.start (some halfNine.negate)) = some (⟨3,4⟩,[]) := by kernel_rfl
#guard (parsed (order "/*\n*/5" "ab")).isNone
#guard (parsed (order "5" "ab" ++ "alert(log);")).isNone
#guard (parsed (cross "sab")).isNone
#guard (parsed (borrowedCall "{}")).isNone
#guard (parsed (one "0x1000000000,6" "0")).isNone
#guard (parsed (one "0x100000000n,6" "0")).isNone
#guard (parsed (one "0x100000000_,6" "0")).isNone
#guard (parsed (one "4.55,6" "2")).isNone
#guard (parsed (one "4.5x,6" "2")).isNone
#guard (parsed (one "0,6,7" "6")).isNone
#guard (parsed (ordinary ++ test "0" "7")).isNone
#guard (parsed (ordinary ++ "var start=4,end=5;var " ++ test "end,start" "0")).isNone
#guard (parsed (ordinary ++ "var start=4;var " ++ test "end" "3")).isNone
#guard (parsed (ordinary ++ "var " ++ test "4" "3")).isNone


end JsProof.Test262.BufferSlice.Tests

#print axioms JsProof.Objects.Buffers.Slice.halfNine
#print axioms JsProof.Objects.Buffers.Slice.exact_half
#print axioms JsProof.Objects.Buffers.Slice.half_truncated
#print axioms JsProof.Objects.Buffers.Slice.minus_half_truncated
#print axioms JsProof.Objects.Buffers.Slice.Hook
#print axioms JsProof.Objects.Buffers.Slice.Args
#print axioms JsProof.Objects.Buffers.Slice.Hook.object
#print axioms JsProof.Objects.Buffers.Slice.basis
#print axioms JsProof.Objects.Buffers.Slice.hookCall
#print axioms JsProof.Objects.Buffers.Slice.argumentOps
#print axioms JsProof.Objects.Buffers.Slice.convert
#print axioms JsProof.Objects.Buffers.Slice.convert_order
#print axioms JsProof.Objects.Buffers.Slice.coerced
#print axioms JsProof.Objects.Buffers.Slice.Arguments
#print axioms JsProof.Objects.Buffers.Slice.convertArgs
#print axioms JsProof.Objects.Buffers.Slice.plan
#print axioms JsProof.Objects.Buffers.Slice.plan_bounded
#print axioms JsProof.Objects.Buffers.Slice.default_end
#print axioms JsProof.Objects.Buffers.Slice.default_start
#print axioms JsProof.Objects.Buffers.Slice.ordered
#print axioms JsProof.Test262.BufferSlice.methodId
#print axioms JsProof.Test262.BufferSlice.holder
#print axioms JsProof.Test262.BufferSlice.sliceKey
#print axioms JsProof.Test262.BufferSlice.intrinsic
#print axioms JsProof.Test262.BufferSlice.deny
#print axioms JsProof.Test262.BufferSlice.lookup
#print axioms JsProof.Test262.BufferSlice.method_found
#print axioms JsProof.Test262.BufferSlice.openMethod
#print axioms JsProof.Test262.BufferSlice.extensible
#print axioms JsProof.Test262.BufferSlice.Receiver
#print axioms JsProof.Test262.BufferSlice.Receiver.slots
#print axioms JsProof.Test262.BufferSlice.borrowed
#print axioms JsProof.Test262.BufferSlice.cross_brand
#print axioms JsProof.Test262.BufferSlice.ordinary_rejected
#print axioms JsProof.Test262.BufferSlice.primitive_rejected
#print axioms JsProof.Test262.BufferSlice.Expect
#print axioms JsProof.Test262.BufferSlice.Trial
#print axioms JsProof.Test262.BufferSlice.Program
#print axioms JsProof.Test262.BufferSlice.Program.shared
#print axioms JsProof.Test262.BufferSlice.Program.count
#print axioms JsProof.Test262.BufferSlice.observe
#print axioms JsProof.Test262.BufferSlice.length_observed
#print axioms JsProof.Test262.BufferSlice.log_observed
#print axioms JsProof.Test262.BufferSlice.Hit
#print axioms JsProof.Test262.BufferSlice.step
#print axioms JsProof.Test262.BufferSlice.Step
#print axioms JsProof.Test262.BufferSlice.step_iff
#print axioms JsProof.Test262.BufferSlice.Step.bounds
#print axioms JsProof.Test262.BufferSlice.Step.copyBytes
#print axioms JsProof.Test262.BufferSlice.extended
#print axioms JsProof.Test262.BufferSlice.extended_selected
#print axioms JsProof.Test262.BufferSlice.Step.fresh
#print axioms JsProof.Test262.BufferSlice.Step.ordered
#print axioms JsProof.Test262.BufferSlice.trace
#print axioms JsProof.Test262.BufferSlice.Calls
#print axioms JsProof.Test262.BufferSlice.trace_iff
#print axioms JsProof.Test262.BufferSlice.Calls.count
#print axioms JsProof.Test262.BufferSlice.Fresh
#print axioms JsProof.Test262.BufferSlice.Calls.fresh
#print axioms JsProof.Test262.BufferSlice.Record
#print axioms JsProof.Test262.BufferSlice.Record.count
#print axioms JsProof.Test262.BufferSlice.run
#print axioms JsProof.Test262.BufferSlice.Runs
#print axioms JsProof.Test262.BufferSlice.run_iff
#print axioms JsProof.Test262.BufferSlice.Runs.count
#print axioms JsProof.Test262.BufferSlice.Runs.distinct
#print axioms JsProof.Test262.BufferSlice.delimiter
#print axioms JsProof.Test262.BufferSlice.extra
#print axioms JsProof.Test262.BufferSlice.scan
#print axioms JsProof.Test262.BufferSlice.lex
#print axioms JsProof.Test262.BufferSlice.Scanned
#print axioms JsProof.Test262.BufferSlice.scan_sound
#print axioms JsProof.Test262.BufferSlice.scanned
#print axioms JsProof.Test262.BufferSlice.Read.number
#print axioms JsProof.Test262.BufferSlice.Read.optional
#print axioms JsProof.Test262.BufferSlice.Read.arguments
#print axioms JsProof.Test262.BufferSlice.Read.endCheck
#print axioms JsProof.Test262.BufferSlice.Read.lengthCheck
#print axioms JsProof.Test262.BufferSlice.Read.result
#print axioms JsProof.Test262.BufferSlice.Read.direct
#print axioms JsProof.Test262.BufferSlice.Read.declared
#print axioms JsProof.Test262.BufferSlice.Read.repeated
#print axioms JsProof.Test262.BufferSlice.Read.zero
#print axioms JsProof.Test262.BufferSlice.Read.argument
#print axioms JsProof.Test262.BufferSlice.Read.effects
#print axioms JsProof.Test262.BufferSlice.Read.lengths
#print axioms JsProof.Test262.BufferSlice.Read.property
#print axioms JsProof.Test262.BufferSlice.Read.ctor
#print axioms JsProof.Test262.BufferSlice.Read.borrowedHead
#print axioms JsProof.Test262.BufferSlice.Read.probe
#print axioms JsProof.Test262.BufferSlice.Read.primitives
#print axioms JsProof.Test262.BufferSlice.Read.objects
#print axioms JsProof.Test262.BufferSlice.Read.cross
#print axioms JsProof.Test262.BufferSlice.Read.invalid
#print axioms JsProof.Test262.BufferSlice.parse
#print axioms JsProof.Test262.BufferSlice.succeeds
#print axioms JsProof.Test262.BufferSlice.check
#print axioms JsProof.Test262.BufferSlice.Effects
#print axioms JsProof.Test262.BufferSlice.succeeds_iff
#print axioms JsProof.Test262.BufferSlice.check_iff
#print axioms JsProof.Test262.BufferSlice.Pass
#print axioms JsProof.Test262.BufferSlice.pass_both
#print axioms JsProof.Test262.BufferSlice.pass_sloppy
#print axioms JsProof.Test262.BufferSlice.pass_strict
#print axioms JsProof.Test262.BufferSlice.replay
#print axioms JsProof.Test262.BufferSlice.Pass.checked
