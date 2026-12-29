import Test262BufferBuild
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.BufferBuild.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open JsProof.Objects.Buffers.Build

def parsed (s : String) : Option Program := do
  let .ok ts := lex s | none
  parse ts

def pass (s : String) := ((parsed s).map check).getD false

def caught (kind arg : String) := "assert.throws(" ++ kind ++ ",function(){" ++ arg ++ ";});"
def range (arg : String) := caught "RangeError" ("new ArrayBuffer(" ++ arg ++ ")")
def options (arg desired : String) :=
  "assert.sameValue(new SharedArrayBuffer(3," ++ arg ++ ").growable," ++ desired ++ ");"
def bytes (n : String) := "var view=new DataView(new ArrayBuffer(" ++ n ++ "));"
def probe (i expected : String) := "assert.sameValue(view.getUint8(" ++ i ++ ")," ++ expected ++ ");"

example : pass ("var buffer=new ArrayBuffer();assert.sameValue(buffer.byteLength,0);") = true :=
  by kernel_rfl
example : pass ("var positiveZero=new ArrayBuffer(+0);assert.sameValue(positiveZero.byteLength,0);" ++
    "var negativeZero=new ArrayBuffer(-0);assert.sameValue(negativeZero.byteLength,0);") = true :=
  by kernel_rfl
example : pass (range "9007199254740992" ++ range "Infinity") = true := by kernel_rfl
example : pass (range "-1" ++ range "-1.1" ++ range "-Infinity") = true := by kernel_rfl
example : pass (range "2,{maxByteLength:1}") = true := by kernel_rfl
example : pass (range "2,{maxByteLength:-1}") = true := by kernel_rfl
example : pass (range "2,{maxByteLength:9007199254740992}") = true := by kernel_rfl
example : pass (range "2,{maxByteLength:2}") = false := by kernel_rfl
example : pass (range "9007199254740991") = false := by kernel_rfl
example : pass (range "65537") = false := by kernel_rfl
example : pass (range "-0") = false := by kernel_rfl
example : pass (options "{maxByteLength:3}" "true") = true := by kernel_rfl
example : pass (options "{maxByteLength:undefined}" "false" ++ options "{}" "false") = true :=
  by kernel_rfl
example : pass (options "1n" "false" ++ options "Symbol(3)" "false") = true := by kernel_rfl
example : pass (options "true" "false" ++ options "'x'" "false" ++ options "null" "false")
    = true := by kernel_rfl
example : pass (options "9" "true") = false := by kernel_rfl
example : pass (options "{maxByteLength:3}" "false") = false := by kernel_rfl
example : pass (caught "TypeError" "ArrayBuffer()" ++ caught "TypeError" "SharedArrayBuffer(5)") =
    true := by kernel_rfl
example : pass ("var s=Symbol();" ++ caught "TypeError" "new ArrayBuffer(s)") = true :=
    by kernel_rfl
example : pass (bytes "2" ++ probe "0" "0" ++ probe "1" "0") = true := by kernel_rfl
example : pass (bytes "2" ++ probe "2" "0") = false := by kernel_rfl
example : pass (bytes "1" ++ probe "0" "1") = false := by kernel_rfl

def poisoned (nl : String) :=
  "var options={get maxByteLength(){throw " ++ nl ++ "new Test262Error();}};" ++
    caught "Test262Error" "new SharedArrayBuffer(0,options)"
def valueFault := "var len={valueOf:function(){throw new Test262Error();}};"
def hostile (left right nl : String) :=
  "var log=[];var options={maxByteLength:{" ++
  "toString:function(){log.push('toString');return " ++ nl ++ "{};}," ++
  "valueOf:function(){log.push('valueOf');return {};}}};" ++
  caught "TypeError" "new ArrayBuffer(0,options)" ++
  "assert.sameValue(log.length,2);assert.sameValue(log[0],'" ++ left ++ "');" ++
  "assert.sameValue(log[1],'" ++ right ++ "');"
example : pass (poisoned "") = true := by kernel_rfl
example : pass (valueFault ++ caught "Test262Error" "new ArrayBuffer(len)") = true := by kernel_rfl
example : pass (valueFault ++ caught "TypeError" "new ArrayBuffer(len)") = false := by kernel_rfl
example : pass (hostile "valueOf" "toString" "") = true := by kernel_rfl
example : pass (hostile "toString" "valueOf" "") = false := by kernel_rfl
#guard (parsed (poisoned "/*\n*/")).isNone
#guard (parsed (hostile "valueOf" "toString" "\n")).isNone
#guard (parsed (valueFault ++ caught "TypeError" "new ArrayBuffer(s)")).isNone
#guard (parsed (options "1n0" "false")).isNone
#guard (parsed (range "9007199254740992n")).isNone
#guard (parsed (range "9007199254740992e0")).isNone
#guard (parsed (range "1,{maxByteLength:0,other:0}")).isNone
#guard (parsed (range "1,{maxByteLength:1},0")).isNone
#guard (parsed (range "1,{get maxByteLength(){throw 'bad';}}")).isNone
#guard (parsed (range "-1" ++ "alert(0);")).isNone
#guard (parsed (bytes "2" ++ "assert.sameValue(view.getUint16(1),0);")).isNone

def outcome (r : Build.Request) :=
  (create bounded r).map fun t => (t.1,t.2.extra)

example : outcome {shared := false,target := .absent,length := .throwing,options := .poisoned} =
    some (.error .type,[]) := by kernel_rfl
example : outcome {shared := true,length := .throwing,options := .poisoned} =
    some (.error (.thrown testError),[.valueOf]) := by kernel_rfl
example : outcome {shared := false,length := .symbol,options := .poisoned} =
    some (.error .type,[]) := by kernel_rfl
example : outcome {shared := true,length := .valueOf 0,options := .poisoned} =
    some (.error (.thrown testError),[.valueOf,.getMax,.callMax]) := by kernel_rfl
example : outcome {shared := true,length := .toString 3,options := .field (.valueOf 2),target := .throwsDummy} = some (.error .range,[.inherited,.toString,.getMax,.valueOf]) :=
    by kernel_rfl
example : outcome {shared := false,length := .valueOf 3,options := .field (.valueOf 3),target := .throwsDummy} =
    some (.error (.thrown dummyError),[.valueOf,.getMax,.valueOf,.getPrototype,.callPrototype]) :=
    by kernel_rfl
example : outcome {shared := true,length := .valueOf 1,options := .field (.valueOf 3)} =
    some (.ok ⟨16,4,.shared 1 (some 3)⟩,
      [.valueOf,.getMax,.valueOf,.getPrototype,.allocate 3 (some 3)]) := by kernel_rfl
example : outcome {shared := false,length := .valueOf 1,options := .field (.valueOf 3)} =
    some (.ok ⟨16,4,.array 1 (some 3)⟩,
      [.valueOf,.getMax,.valueOf,.getPrototype,.allocate 1 (some 3)]) := by kernel_rfl

#guard (parsed (range "0,{maxByteLength:9007199254740992n}")).isNone
#guard (parsed (range "0,{maxByteLength:9007199254740992e0}")).isNone
#guard (parsed (range "0,{maxByteLength:9007199254740992.0}")).isNone


end JsProof.Test262.BufferBuild.Tests

#print axioms JsProof.Objects.Buffers.Build.Atom
#print axioms JsProof.Objects.Buffers.Build.Options
#print axioms JsProof.Objects.Buffers.Build.Target
#print axioms JsProof.Objects.Buffers.Build.Request
#print axioms JsProof.Objects.Buffers.Build.Event
#print axioms JsProof.Objects.Buffers.Build.Error
#print axioms JsProof.Objects.Buffers.Build.State
#print axioms JsProof.Objects.Buffers.Build.Step
#print axioms JsProof.Objects.Buffers.Build.mark
#print axioms JsProof.Objects.Buffers.Build.Atom.value
#print axioms JsProof.Objects.Buffers.Build.Atom.object
#print axioms JsProof.Objects.Buffers.Build.Options.value
#print axioms JsProof.Objects.Buffers.Build.Options.argument
#print axioms JsProof.Objects.Buffers.Build.maxKey
#print axioms JsProof.Objects.Buffers.Build.protoKey
#print axioms JsProof.Objects.Buffers.Build.Options.object
#print axioms JsProof.Objects.Buffers.Build.Target.desc
#print axioms JsProof.Objects.Buffers.Build.setup
#print axioms JsProof.Objects.Buffers.Build.testError
#print axioms JsProof.Objects.Buffers.Build.dummyError
#print axioms JsProof.Objects.Buffers.Build.getter
#print axioms JsProof.Objects.Buffers.Build.callAtom
#print axioms JsProof.Objects.Buffers.Build.callback
#print axioms JsProof.Objects.Buffers.Build.asNumeric
#print axioms JsProof.Objects.Buffers.Build.ops
#print axioms JsProof.Objects.Buffers.Build.number
#print axioms JsProof.Objects.Buffers.Build.number_iff
#print axioms JsProof.Objects.Buffers.Build.nonprimitive
#print axioms JsProof.Objects.Buffers.Build.inherited
#print axioms JsProof.Objects.Buffers.Build.next
#print axioms JsProof.Objects.Buffers.Build.Then
#print axioms JsProof.Objects.Buffers.Build.then_iff
#print axioms JsProof.Objects.Buffers.Build.capture
#print axioms JsProof.Objects.Buffers.Build.index
#print axioms JsProof.Objects.Buffers.Build.convert
#print axioms JsProof.Objects.Buffers.Build.Returned
#print axioms JsProof.Objects.Buffers.Build.captured
#print axioms JsProof.Objects.Buffers.Build.Converted
#print axioms JsProof.Objects.Buffers.Build.convert_iff
#print axioms JsProof.Objects.Buffers.Build.index_iff
#print axioms JsProof.Objects.Buffers.Build.optional
#print axioms JsProof.Objects.Buffers.Build.maxOption
#print axioms JsProof.Objects.Buffers.Build.CheckedMax
#print axioms JsProof.Objects.Buffers.Build.max_iff
#print axioms JsProof.Objects.Buffers.Build.prototype
#print axioms JsProof.Objects.Buffers.Build.Selected
#print axioms JsProof.Objects.Buffers.Build.prototype_iff
#print axioms JsProof.Objects.Buffers.Build.Fresh
#print axioms JsProof.Objects.Buffers.Build.Host
#print axioms JsProof.Objects.Buffers.Build.bounded
#print axioms JsProof.Objects.Buffers.Build.requested
#print axioms JsProof.Objects.Buffers.Build.allocate
#print axioms JsProof.Objects.Buffers.Build.choose
#print axioms JsProof.Objects.Buffers.Build.create
#print axioms JsProof.Objects.Buffers.Build.Chosen
#print axioms JsProof.Objects.Buffers.Build.choose_iff
#print axioms JsProof.Objects.Buffers.Build.Created
#print axioms JsProof.Objects.Buffers.Build.create_iff
#print axioms JsProof.Objects.Buffers.Build.Created.unique
#print axioms JsProof.Objects.Buffers.Build.Created.success
#print axioms JsProof.Objects.Buffers.Build.skipped
#print axioms JsProof.Objects.Buffers.Build.before_prototype
#print axioms JsProof.Objects.Buffers.Build.before_allocation
#print axioms JsProof.Test262.BufferBuild.readByte
#print axioms JsProof.Test262.BufferBuild.read_iff
#print axioms JsProof.Test262.BufferBuild.Test
#print axioms JsProof.Test262.BufferBuild.Test.count
#print axioms JsProof.Test262.BufferBuild.pushed
#print axioms JsProof.Test262.BufferBuild.answer
#print axioms JsProof.Test262.BufferBuild.verifies
#print axioms JsProof.Test262.BufferBuild.field_checked
#print axioms JsProof.Test262.BufferBuild.order_checked
#print axioms JsProof.Test262.BufferBuild.each_byte
#print axioms JsProof.Test262.BufferBuild.Case
#print axioms JsProof.Test262.BufferBuild.execute
#print axioms JsProof.Test262.BufferBuild.Executed
#print axioms JsProof.Test262.BufferBuild.execute_iff
#print axioms JsProof.Test262.BufferBuild.Program
#print axioms JsProof.Test262.BufferBuild.executeAll
#print axioms JsProof.Test262.BufferBuild.Checked
#print axioms JsProof.Test262.BufferBuild.executeAll_iff
#print axioms JsProof.Test262.BufferBuild.Checked.count
#print axioms JsProof.Test262.BufferBuild.Checked.each
#print axioms JsProof.Test262.BufferBuild.run
#print axioms JsProof.Test262.BufferBuild.Runs
#print axioms JsProof.Test262.BufferBuild.run_iff
#print axioms JsProof.Test262.BufferBuild.delimiter
#print axioms JsProof.Test262.BufferBuild.extra
#print axioms JsProof.Test262.BufferBuild.scan
#print axioms JsProof.Test262.BufferBuild.lex
#print axioms JsProof.Test262.BufferBuild.Scanned
#print axioms JsProof.Test262.BufferBuild.scan_sound
#print axioms JsProof.Test262.BufferBuild.scanned
#print axioms JsProof.Test262.BufferBuild.Read.numeric
#print axioms JsProof.Test262.BufferBuild.Read.signed
#print axioms JsProof.Test262.BufferBuild.Read.atom
#print axioms JsProof.Test262.BufferBuild.Read.option
#print axioms JsProof.Test262.BufferBuild.Read.kind
#print axioms JsProof.Test262.BufferBuild.Read.request
#print axioms JsProof.Test262.BufferBuild.Read.classOf
#print axioms JsProof.Test262.BufferBuild.Read.beginThrows
#print axioms JsProof.Test262.BufferBuild.Read.thrown
#print axioms JsProof.Test262.BufferBuild.Read.inline
#print axioms JsProof.Test262.BufferBuild.Read.declared
#print axioms JsProof.Test262.BufferBuild.Read.repeated
#print axioms JsProof.Test262.BufferBuild.Read.failExpression
#print axioms JsProof.Test262.BufferBuild.Read.usesLength
#print axioms JsProof.Test262.BufferBuild.Read.abrupt
#print axioms JsProof.Test262.BufferBuild.Read.applyOptions
#print axioms JsProof.Test262.BufferBuild.Read.poisoned
#print axioms JsProof.Test262.BufferBuild.Read.method
#print axioms JsProof.Test262.BufferBuild.Read.item
#print axioms JsProof.Test262.BufferBuild.Read.nonPrimitive
#print axioms JsProof.Test262.BufferBuild.Read.bytesRead
#print axioms JsProof.Test262.BufferBuild.Read.zeros
#print axioms JsProof.Test262.BufferBuild.parse
#print axioms JsProof.Test262.BufferBuild.succeeds
#print axioms JsProof.Test262.BufferBuild.check
#print axioms JsProof.Test262.BufferBuild.Effects
#print axioms JsProof.Test262.BufferBuild.succeeds_iff
#print axioms JsProof.Test262.BufferBuild.check_iff
#print axioms JsProof.Test262.BufferBuild.Pass
#print axioms JsProof.Test262.BufferBuild.pass_both
#print axioms JsProof.Test262.BufferBuild.pass_sloppy
#print axioms JsProof.Test262.BufferBuild.pass_strict
#print axioms JsProof.Test262.BufferBuild.replay
#print axioms JsProof.Test262.BufferBuild.Pass.checked
