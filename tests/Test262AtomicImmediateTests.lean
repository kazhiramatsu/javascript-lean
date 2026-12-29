import Test262AtomicImmediate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicImmediate.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p

def lead :=
  "assert.sameValue(typeof Atomics.waitAsync, 'function', 'The value of `typeof Atomics.waitAsync` is \"function\"');"

def setup (big := false) (ctor := "SharedArrayBuffer") :=
  let view := if big then "BigInt64Array" else "Int32Array"
  lead ++ "const " ++ (if big then "i64a" else "i32a") ++ " = new " ++ view ++
    "(new " ++ ctor ++ "(" ++ view ++ ".BYTES_PER_ELEMENT * 4));"

def destructured (args result : String) (asyncBit := "false") :=
  "let {async,value}=Atomics.waitAsync(i32a,0," ++ args ++ ");" ++
  "assert.sameValue(async," ++ asyncBit ++ ",'The value of `async` is " ++ asyncBit ++ "');" ++
  "assert.sameValue(value,'" ++ result ++ "','The value of `value` is \"" ++ result ++ "\"');"

def value (args : String) (result := "timed-out") :=
  let q := "Atomics.waitAsync(" ++ args ++ ").value"
  "assert.sameValue(" ++ q ++ ",'" ++ result ++ "','The value of " ++ q ++ " is \"" ++ result ++ "\"');"

def exoticDefinition (item : String) :=
  "const toPrimitive = {[Symbol.toPrimitive]() {return " ++ item ++ ";}};"

example : test (setup false ++ destructured "1,0" "not-equal") = true := by kernel_rfl
example : test (setup false ++ destructured "1" "not-equal") true = true := by kernel_rfl
example : test (setup false ++ destructured "0,-1" "timed-out") = true := by kernel_rfl
example : test (setup false ++ destructured "0" "timed-out") = false := by kernel_rfl
example : test (setup false ++ destructured "0,null" "not-equal") = false := by kernel_rfl
example : test (setup false ++ destructured "1,0" "timed-out") = false := by kernel_rfl
example : test (setup false ++ destructured "1" "not-equal" "true") = false := by kernel_rfl
example : test (setup false "ArrayBuffer" ++ destructured "1" "not-equal") = false := by kernel_rfl
example : test (setup false) = false := by kernel_rfl
example : test (setup true ++ value "i64a, 0, 0n, null") = true := by kernel_rfl
example : test (setup false ++ value "i32a, 0, 0, false") true = true := by kernel_rfl
example : test (setup false ++ value "i32a, 0, 0, valueOf") = false := by kernel_rfl
example : test (setup false ++ value "i32a, 0, 0n, null") = false := by kernel_rfl
example : test (setup true ++ value "i64a, 0, 0, null") = false := by kernel_rfl
example : test (setup true ++ value "i64a, 0, 0n, null" ++ "extra();") = false := by kernel_rfl
example : test (setup true ++ exoticDefinition "null" ++ value "i64a, 0, 0n, toPrimitive" ++
    value "i64a, 0, 0n, false") = true := by kernel_rfl
example : test (setup true ++ exoticDefinition "\nnull" ++ value "i64a, 0, 0n, toPrimitive") =
    false := by kernel_rfl
example : test (setup true ++ exoticDefinition "undefined" ++
    value "i64a, 0, 0n, toPrimitive") = false := by kernel_rfl

example : choose 42 0 .zero = some .mismatch := by kernel_rfl
example : choose 42 42 .infinity = none := by kernel_rfl
example : choose 42 42 .zero = some .timed := by kernel_rfl
example : clamp .posInfinity = .infinity := by kernel_rfl
example : clamp .negInfinity = .zero := by kernel_rfl
example : clamp .nan = .infinity := by kernel_rfl
example : clamp .negZero = .zero := by kernel_rfl


end JsProof.Test262.AtomicImmediate.Tests

#print axioms JsProof.Test262.AtomicImmediate.Atom
#print axioms JsProof.Test262.AtomicImmediate.Atom.num
#print axioms JsProof.Test262.AtomicImmediate.Receiver
#print axioms JsProof.Test262.AtomicImmediate.Method
#print axioms JsProof.Test262.AtomicImmediate.Dispatch
#print axioms JsProof.Test262.AtomicImmediate.Context
#print axioms JsProof.Test262.AtomicImmediate.Timeout
#print axioms JsProof.Test262.AtomicImmediate.invoked
#print axioms JsProof.Test262.AtomicImmediate.Delay
#print axioms JsProof.Test262.AtomicImmediate.clamp
#print axioms JsProof.Test262.AtomicImmediate.coerce
#print axioms JsProof.Test262.AtomicImmediate.coerce_iff
#print axioms JsProof.Test262.AtomicImmediate.omitted
#print axioms JsProof.Test262.AtomicImmediate.null_or_false
#print axioms JsProof.Test262.AtomicImmediate.negative
#print axioms JsProof.Test262.AtomicImmediate.fallback
#print axioms JsProof.Test262.AtomicImmediate.exotic
#print axioms JsProof.Test262.AtomicImmediate.Answer
#print axioms JsProof.Test262.AtomicImmediate.Answer.name
#print axioms JsProof.Test262.AtomicImmediate.Answer.string
#print axioms JsProof.Test262.AtomicImmediate.choose
#print axioms JsProof.Test262.AtomicImmediate.Immediate
#print axioms JsProof.Test262.AtomicImmediate.choose_iff
#print axioms JsProof.Test262.AtomicImmediate.outside_iff
#print axioms JsProof.Test262.AtomicImmediate.asyncKey
#print axioms JsProof.Test262.AtomicImmediate.valueKey
#print axioms JsProof.Test262.AtomicImmediate.empty
#print axioms JsProof.Test262.AtomicImmediate.mark
#print axioms JsProof.Test262.AtomicImmediate.filled
#print axioms JsProof.Test262.AtomicImmediate.descriptors
#print axioms JsProof.Test262.AtomicImmediate.External
#print axioms JsProof.Test262.AtomicImmediate.World
#print axioms JsProof.Test262.AtomicImmediate.initial
#print axioms JsProof.Test262.AtomicImmediate.publish
#print axioms JsProof.Test262.AtomicImmediate.fresh
#print axioms JsProof.Test262.AtomicImmediate.keeps
#print axioms JsProof.Test262.AtomicImmediate.no_jobs
#print axioms JsProof.Test262.AtomicImmediate.reads
#print axioms JsProof.Test262.AtomicImmediate.Environment
#print axioms JsProof.Test262.AtomicImmediate.admitted
#print axioms JsProof.Test262.AtomicImmediate.fmt
#print axioms JsProof.Test262.AtomicImmediate.area
#print axioms JsProof.Test262.AtomicImmediate.gate
#print axioms JsProof.Test262.AtomicImmediate.sized
#print axioms JsProof.Test262.AtomicImmediate.compared
#print axioms JsProof.Test262.AtomicImmediate.inspected
#print axioms JsProof.Test262.AtomicImmediate.Query
#print axioms JsProof.Test262.AtomicImmediate.Response
#print axioms JsProof.Test262.AtomicImmediate.respond
#print axioms JsProof.Test262.AtomicImmediate.Responds
#print axioms JsProof.Test262.AtomicImmediate.respond_iff
#print axioms JsProof.Test262.AtomicImmediate.Responds.unique
#print axioms JsProof.Test262.AtomicImmediate.Responds.memory
#print axioms JsProof.Test262.AtomicImmediate.Responds.empty_block
#print axioms JsProof.Test262.AtomicImmediate.Responds.object
#print axioms JsProof.Test262.AtomicImmediate.Probe
#print axioms JsProof.Test262.AtomicImmediate.Probe.enabled
#print axioms JsProof.Test262.AtomicImmediate.Probe.count
#print axioms JsProof.Test262.AtomicImmediate.Probe.accepts
#print axioms JsProof.Test262.AtomicImmediate.Probe.Checked
#print axioms JsProof.Test262.AtomicImmediate.accept_iff
#print axioms JsProof.Test262.AtomicImmediate.Probe.Checked.pair_matches
#print axioms JsProof.Test262.AtomicImmediate.Good
#print axioms JsProof.Test262.AtomicImmediate.good_iff
#print axioms JsProof.Test262.AtomicImmediate.Good.bytes
#print axioms JsProof.Test262.AtomicImmediate.Program
#print axioms JsProof.Test262.AtomicImmediate.Program.total
#print axioms JsProof.Test262.AtomicImmediate.run
#print axioms JsProof.Test262.AtomicImmediate.Runs
#print axioms JsProof.Test262.AtomicImmediate.run_iff
#print axioms JsProof.Test262.AtomicImmediate.Atom.label
#print axioms JsProof.Test262.AtomicImmediate.Receiver.label
#print axioms JsProof.Test262.AtomicImmediate.Timeout.suffix
#print axioms JsProof.Test262.AtomicImmediate.Query.label
#print axioms JsProof.Test262.AtomicImmediate.readAtom
#print axioms JsProof.Test262.AtomicImmediate.definition
#print axioms JsProof.Test262.AtomicImmediate.header
#print axioms JsProof.Test262.AtomicImmediate.readTimeout
#print axioms JsProof.Test262.AtomicImmediate.query
#print axioms JsProof.Test262.AtomicImmediate.same
#print axioms JsProof.Test262.AtomicImmediate.answer
#print axioms JsProof.Test262.AtomicImmediate.direct
#print axioms JsProof.Test262.AtomicImmediate.directList
#print axioms JsProof.Test262.AtomicImmediate.lex
#print axioms JsProof.Test262.AtomicImmediate.pair
#print axioms JsProof.Test262.AtomicImmediate.readProgram
#print axioms JsProof.Test262.AtomicImmediate.parse
#print axioms JsProof.Test262.AtomicImmediate.consumed
#print axioms JsProof.Test262.AtomicImmediate.succeeds
#print axioms JsProof.Test262.AtomicImmediate.check
#print axioms JsProof.Test262.AtomicImmediate.Effects
#print axioms JsProof.Test262.AtomicImmediate.succeeds_iff
#print axioms JsProof.Test262.AtomicImmediate.check_iff
#print axioms JsProof.Test262.AtomicImmediate.Pass
#print axioms JsProof.Test262.AtomicImmediate.pass_both
#print axioms JsProof.Test262.AtomicImmediate.pass_sloppy
#print axioms JsProof.Test262.AtomicImmediate.pass_strict
#print axioms JsProof.Test262.AtomicImmediate.replay
#print axioms JsProof.Test262.AtomicImmediate.Pass.observes
