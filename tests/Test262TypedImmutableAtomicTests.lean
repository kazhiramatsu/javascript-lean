import Test262TypedImmutableAtomic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.TypedImmutableAtomic.Tests


def test (s : String) : Bool :=
  match lexAll s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => verify p

def head := "testWithAllTypedArrayConstructors(function(TA,makeCtorArg){var calls=[];"
def hook (name n : String) := "var " ++ name ++
  "={valueOf(){calls.push('" ++ name ++ ".valueOf');return " ++ n ++ ";}};"
def make := "var ta=new TA(makeCtorArg(8));"
def write (op : String) :=
  let cas := op == "compareExchange"
  let values := if cas then hook "expectedValue" "0" ++ hook "replacementValue" "1"
    else hook "value" "1"
  let args := if cas then "expectedValue,replacementValue" else "value"
  head ++ hook "index" "0" ++ values ++ make ++
  "assert.throws(TypeError,function(){Atomics." ++ op ++ "(ta,index," ++ args ++ ");});" ++
  "assert.compareArray(calls,[]);},null,['immutable']);"

def read :=
  "var waitableTypedArrayConstructors=[Int32Array];" ++
  "if(typeof BigInt64Array!=='undefined'){waitableTypedArrayConstructors.push(BigInt64Array);}" ++
  head ++ hook "index" "0" ++ hook "count" "1" ++ make ++
  "assert.sameValue(Atomics.notify(ta,index,count),0);" ++
  "assert.compareArray(calls,['index.valueOf','count.valueOf']);}," ++
  "waitableTypedArrayConstructors,['immutable']);"

#guard test (write "add")
#guard test (write "and")
#guard test (write "compareExchange")
#guard test (write "exchange")
#guard test (write "or")
#guard test (write "store")
#guard test (write "sub")
#guard test (write "xor")
#guard test read
#guard !test (write "load")
#guard !test (write "wait")
#guard !test (write "notify")
#guard !test (write "copy")
#guard !test ((write "add").replace "calls,[]" "calls,['index.valueOf']")
#guard !test ((write "add").replace "TypeError" "RangeError")
#guard !test ((write "xor").replace "index,value" "value,index")
#guard !test ((write "and").replace "'immutable'" "'arraybuffer'")
#guard !test ((write "or").replace "null," "[],")
#guard !test ((write "store").replace "makeCtorArg(8)" "8")
#guard !test ((write "store").replace "makeCtorArg(8)" "makeCtorArg(0)")
#guard !test ((write "compareExchange").replace "expectedValue,replacementValue"
  "replacementValue,expectedValue")
#guard !test ((write "compareExchange").replace "expectedValue,replacementValue" "expectedValue")
#guard !test ((write "compareExchange").replace ".compareExchange(" ".exchange(")
#guard !test (read.replace "Int32Array" "Float64Array")
#guard !test (read.replace "BigInt64Array" "BigUint64Array")
#guard !test (read.replace "!==" "===")
#guard !test (read.replace "!==" "!=")
#guard !test (read.replace "Constructors=[Int32Array]" "Constructors>[Int32Array]")
#guard !test (read.replace "count),0" "count),1")
#guard !test (read.replace "return 1;" "return\n1;")
#guard !test (read.replace "return 0;" "return/*\n*/0;")
#guard !test (read.replace "index,count" "count,index")
#guard !test (read.replace "['index.valueOf','count.valueOf']" "['count.valueOf','index.valueOf']")
#guard !test (read.replace "['index.valueOf','count.valueOf']" "[]")
#guard !test (read.replace "waitableTypedArrayConstructors,['immutable']" "null,['immutable']")
#guard !test (read ++ "unknown();")

def unexpected : AtomicAccess.Request Nat := fun n => (.error .test262Error,n+1)
def willFail : ConvertCount Nat := fun n => (.error .test262Error,n+10)
def good : AtomicAccess.Request Nat := fun n => (.ok 0,n+1)
def late (_ : AtomicAccess.Location) (n : Nat) : Except AtomicAccess.Fault Nat × Nat :=
  (.ok n,n+100)
open TypedImmutableGate (slots)

example : invoke .add (slots .int32 0) (setup .int32 0) (.object 3)
    unexpected late 7 = (.error .typeError,7) := (prepared _ _).denied rfl _ _ _
example : invoke .store (slots .float64 8) (setup .float64 8) (.object 3)
    good late 9 = (.error .typeError,9) := (prepared _ _).denied rfl _ _ _
example : invoke .load (slots .int32 8) (setup .int32 8) (.object 3)
    good late 3 = (.ok 4,104) := by kernel_rfl
example : notify (slots .int32 8) (setup .int32 8) (.object 3) unexpected willFail 0 =
    (.error .test262Error,1) := by kernel_rfl
example : notify (slots .int32 0) (setup .int32 0) (.object 3) good willFail 0 =
    (.error .rangeError,1) := by kernel_rfl
example : notify (slots .bigInt64 8) (setup .bigInt64 8) (.object 3) good willFail 0 =
    (.error .test262Error,11) := by kernel_rfl
example : notify (slots .uint8 8) (setup .uint8 8) (.object 3) good willFail 0 =
    (.error .typeError,0) := by kernel_rfl
example : (enrolled .add true true true).length = 12 := by kernel_rfl
example : enrolled .notify true true true = [.int32,.bigInt64] := by kernel_rfl
example : enrolled .notify false false true = [.int32] := by kernel_rfl
example : (enrolled .band false false false).length = 9 := by kernel_rfl


end JsProof.Test262.TypedImmutableAtomic.Tests

#print axioms JsProof.Test262.TypedImmutableAtomic.mode
#print axioms JsProof.Test262.TypedImmutableAtomic.target
#print axioms JsProof.Test262.TypedImmutableAtomic.invoke
#print axioms JsProof.Test262.TypedImmutableAtomic.locked
#print axioms JsProof.Test262.TypedImmutableAtomic.unchanged
#print axioms JsProof.Test262.TypedImmutableAtomic.regular
#print axioms JsProof.Test262.TypedImmutableAtomic.read_access
#print axioms JsProof.Test262.TypedImmutableAtomic.setup
#print axioms JsProof.Test262.TypedImmutableAtomic.Ready
#print axioms JsProof.Test262.TypedImmutableAtomic.prepared
#print axioms JsProof.Test262.TypedImmutableAtomic.Ready.denied
#print axioms JsProof.Test262.TypedImmutableAtomic.byte_count
#print axioms JsProof.Test262.TypedImmutableAtomic.Receipt
#print axioms JsProof.Test262.TypedImmutableAtomic.ConvertCount
#print axioms JsProof.Test262.TypedImmutableAtomic.finishNotify
#print axioms JsProof.Test262.TypedImmutableAtomic.notify
#print axioms JsProof.Test262.TypedImmutableAtomic.Waitable
#print axioms JsProof.Test262.TypedImmutableAtomic.Ready.canNotify
#print axioms JsProof.Test262.TypedImmutableAtomic.Ready.badLane
#print axioms JsProof.Test262.TypedImmutableAtomic.indexError
#print axioms JsProof.Test262.TypedImmutableAtomic.indexOutside
#print axioms JsProof.Test262.TypedImmutableAtomic.afterIndex
#print axioms JsProof.Test262.TypedImmutableAtomic.countError
#print axioms JsProof.Test262.TypedImmutableAtomic.notified_iff
#print axioms JsProof.Test262.TypedImmutableAtomic.Log
#print axioms JsProof.Test262.TypedImmutableAtomic.Store
#print axioms JsProof.Test262.TypedImmutableAtomic.realm
#print axioms JsProof.Test262.TypedImmutableAtomic.append
#print axioms JsProof.Test262.TypedImmutableAtomic.methods
#print axioms JsProof.Test262.TypedImmutableAtomic.Pushed
#print axioms JsProof.Test262.TypedImmutableAtomic.pushes
#print axioms JsProof.Test262.TypedImmutableAtomic.indexRequest
#print axioms JsProof.Test262.TypedImmutableAtomic.countRequest
#print axioms JsProof.Test262.TypedImmutableAtomic.Coerced
#print axioms JsProof.Test262.TypedImmutableAtomic.coerced
#print axioms JsProof.Test262.TypedImmutableAtomic.Notified
#print axioms JsProof.Test262.TypedImmutableAtomic.notified
#print axioms JsProof.Test262.TypedImmutableAtomic.Tokens
#print axioms JsProof.Test262.TypedImmutableAtomic.lexAll
#print axioms JsProof.Test262.TypedImmutableAtomic.Program
#print axioms JsProof.Test262.TypedImmutableAtomic.Read.selectors
#print axioms JsProof.Test262.TypedImmutableAtomic.Read.head
#print axioms JsProof.Test262.TypedImmutableAtomic.Read.hook
#print axioms JsProof.Test262.TypedImmutableAtomic.Read.view
#print axioms JsProof.Test262.TypedImmutableAtomic.Read.expected
#print axioms JsProof.Test262.TypedImmutableAtomic.Read.write
#print axioms JsProof.Test262.TypedImmutableAtomic.Read.readNotify
#print axioms JsProof.Test262.TypedImmutableAtomic.Read.endCall
#print axioms JsProof.Test262.TypedImmutableAtomic.parse
#print axioms JsProof.Test262.TypedImmutableAtomic.enrolled
#print axioms JsProof.Test262.TypedImmutableAtomic.included
#print axioms JsProof.Test262.TypedImmutableAtomic.waitable
#print axioms JsProof.Test262.TypedImmutableAtomic.roster
#print axioms JsProof.Test262.TypedImmutableAtomic.writeClaim
#print axioms JsProof.Test262.TypedImmutableAtomic.notifyClaim
#print axioms JsProof.Test262.TypedImmutableAtomic.verify
#print axioms JsProof.Test262.TypedImmutableAtomic.Stopped
#print axioms JsProof.Test262.TypedImmutableAtomic.Observed
#print axioms JsProof.Test262.TypedImmutableAtomic.Ran
#print axioms JsProof.Test262.TypedImmutableAtomic.ran
#print axioms JsProof.Test262.TypedImmutableAtomic.Passed
#print axioms JsProof.Test262.TypedImmutableAtomic.verified
#print axioms JsProof.Test262.TypedImmutableAtomic.verify_iff
#print axioms JsProof.Test262.TypedImmutableAtomic.Pass
#print axioms JsProof.Test262.TypedImmutableAtomic.passBoth
#print axioms JsProof.Test262.TypedImmutableAtomic.replay
#print axioms JsProof.Test262.TypedImmutableAtomic.Pass.visits
