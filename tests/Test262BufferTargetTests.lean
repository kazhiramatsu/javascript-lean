import Test262BufferTarget
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.BufferTarget.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open JsProof.Objects.Buffers.Build

def parsed (s : String) : Option Program := do
  let .ok ts := lex s | none
  parse ts

def pass (s : String) (empty : Bool := false) :=
  ((parsed s).map (approved empty)).getD false

def dummy := "function DummyError(){}"
def bound := "function(){}.bind(null)"
def define := "var newTarget=" ++ bound ++
    ";Object.defineProperty(newTarget,'prototype',{get:function(){"
def call (argv : String) := "Reflect.construct(SharedArrayBuffer,[" ++ argv ++ "],newTarget);"
def throwing (arg : String) :=
  dummy ++ define ++ "throw new DummyError();}});" ++
    "assert.throws(DummyError,function(){" ++ call arg ++ "});"

def withOptions (isDummy : Bool) (args len limit : String) (nl := "") :=
  (if isDummy then dummy else "") ++ "let newTarget=Object.defineProperty(" ++ bound ++
    ",'prototype',{get(){throw " ++ nl ++ "new " ++
    (if isDummy then "DummyError" else "Test262Error") ++ "();}});" ++
    "assert.throws(" ++ (if isDummy then "DummyError" else "RangeError") ++
    ",function(){let byteLength=" ++ len ++ ";let options={maxByteLength:" ++
    limit ++ ",};" ++ call args ++ "});"

def huge := "7*1125899906842624"
def fields := "byteLength,options"

example : pass (throwing huge) = true := by kernel_rfl
example : pass (throwing "10") = true := by kernel_rfl
example : pass (throwing "9007199254740992") = false := by kernel_rfl
example : pass (withOptions false fields "7" "6") = true := by kernel_rfl
example : pass (withOptions false fields "7" "7") = false := by kernel_rfl
example : pass (withOptions false "" "7" "6") true = false := by kernel_rfl
example : pass (withOptions true fields "7" "6") = false := by kernel_rfl
example : pass (withOptions true fields "7" "7") = true := by kernel_rfl
example : pass (withOptions true "" "7" "6") true = true := by kernel_rfl
example : pass (withOptions true "" "0" huge) true = true := by kernel_rfl
example : pass (withOptions true "" "0" huge) = false := by kernel_rfl
example : pass (withOptions true fields "0" huge) true = false := by kernel_rfl
example : pass (withOptions true fields "0" huge) = true := by kernel_rfl
example : pass (withOptions true fields "0" "9007199254740992") = false := by kernel_rfl

def introFn := "function newTarget(){}"
def make (target n expected : String) := "var arrayBuffer=Reflect.construct(ArrayBuffer,[" ++
    n ++ "]," ++ target ++ ");assert.sameValue(Object.getPrototypeOf(arrayBuffer)," ++
    expected ++ ".prototype);"
def assign (v : String) (expected := "ArrayBuffer") :=
  "newTarget.prototype=" ++ v ++ ";" ++ make "newTarget" "3" expected
def parents (nl := "") :=
  make "Object" "2" "Object" ++ define ++ "return " ++ nl ++ "Array.prototype;}});" ++
    make "newTarget" "4" "Array"

example : pass (introFn ++ assign "undefined" ++ assign "null" ++ assign "true") = true :=
  by kernel_rfl
example : pass (introFn ++ assign "''" ++ assign "Symbol()" ++ assign "1") = true :=
  by kernel_rfl
example : pass (introFn ++ assign "null" "Object") = false := by kernel_rfl
example : pass (parents "") = true := by kernel_rfl
example : Build.requested true 3 (some 7) = 7 := by kernel_rfl
example : Build.requested false 3 (some 7) = 3 := by kernel_rfl
#guard (parsed (introFn ++ assign "Symbol()" ++ assign "Symbol()")).isNone
#guard (parsed (introFn ++ assign "{}")).isNone
#guard (parsed (parents "/*\n*/")).isNone
#guard (parsed (withOptions true "" "0" huge "/*\n*/")).isNone
#guard (parsed (withOptions true "options" "0" huge)).isNone
#guard (parsed (withOptions true "options,byteLength" "0" huge)).isNone
#guard (parsed (withOptions true "byteLength,options,1" "0" huge)).isNone
#guard (parsed (throwing "7*1125899906842625")).isNone
#guard (parsed (throwing "0" ++ "alert();")).isNone


end JsProof.Test262.BufferTarget.Tests

#print axioms JsProof.Test262.BufferTarget.large
#print axioms JsProof.Test262.BufferTarget.seven_pib
#print axioms JsProof.Test262.BufferTarget.valid_size
#print axioms JsProof.Test262.BufferTarget.Arguments
#print axioms JsProof.Test262.BufferTarget.Arguments.arity
#print axioms JsProof.Test262.BufferTarget.args
#print axioms JsProof.Test262.BufferTarget.withOld
#print axioms JsProof.Test262.BufferTarget.descriptor
#print axioms JsProof.Test262.BufferTarget.setter
#print axioms JsProof.Test262.BufferTarget.defines
#print axioms JsProof.Test262.BufferTarget.assignment
#print axioms JsProof.Test262.BufferTarget.installed
#print axioms JsProof.Test262.BufferTarget.Prepared
#print axioms JsProof.Test262.BufferTarget.valid
#print axioms JsProof.Test262.BufferTarget.prepared_iff
#print axioms JsProof.Test262.BufferTarget.empty_args
#print axioms JsProof.Test262.BufferTarget.afterGet
#print axioms JsProof.Test262.BufferTarget.safe_length
#print axioms JsProof.Test262.BufferTarget.omitted
#print axioms JsProof.Test262.BufferTarget.poison
#print axioms JsProof.Test262.BufferTarget.no_allocation
#print axioms JsProof.Test262.BufferTarget.declared_only
#print axioms JsProof.Test262.BufferTarget.read_limit
#print axioms JsProof.Test262.BufferTarget.comparison
#print axioms JsProof.Test262.BufferTarget.different
#print axioms JsProof.Test262.BufferTarget.Observation
#print axioms JsProof.Test262.BufferTarget.Trial
#print axioms JsProof.Test262.BufferTarget.Trial.request
#print axioms JsProof.Test262.BufferTarget.observe
#print axioms JsProof.Test262.BufferTarget.attempt
#print axioms JsProof.Test262.BufferTarget.Attempt
#print axioms JsProof.Test262.BufferTarget.request_target
#print axioms JsProof.Test262.BufferTarget.attempt_iff
#print axioms JsProof.Test262.BufferTarget.Attempt.parent
#print axioms JsProof.Test262.BufferTarget.Program
#print axioms JsProof.Test262.BufferTarget.emptyArgs
#print axioms JsProof.Test262.BufferTarget.execute
#print axioms JsProof.Test262.BufferTarget.History
#print axioms JsProof.Test262.BufferTarget.run
#print axioms JsProof.Test262.BufferTarget.Runs
#print axioms JsProof.Test262.BufferTarget.run_iff
#print axioms JsProof.Test262.BufferTarget.History.count
#print axioms JsProof.Test262.BufferTarget.lex
#print axioms JsProof.Test262.BufferTarget.Read.call
#print axioms JsProof.Test262.BufferTarget.Read.argsEnd
#print axioms JsProof.Test262.BufferTarget.Read.parent
#print axioms JsProof.Test262.BufferTarget.Read.assignment
#print axioms JsProof.Test262.BufferTarget.Read.assignments
#print axioms JsProof.Test262.BufferTarget.Read.fallbacks
#print axioms JsProof.Test262.BufferTarget.Read.bound
#print axioms JsProof.Test262.BufferTarget.Read.define
#print axioms JsProof.Test262.BufferTarget.Read.start
#print axioms JsProof.Test262.BufferTarget.Read.getKey
#print axioms JsProof.Test262.BufferTarget.Read.finishGetter
#print axioms JsProof.Test262.BufferTarget.Read.boundBegin
#print axioms JsProof.Test262.BufferTarget.Read.parents
#print axioms JsProof.Test262.BufferTarget.Read.thrown
#print axioms JsProof.Test262.BufferTarget.Read.assertion
#print axioms JsProof.Test262.BufferTarget.Read.endCall
#print axioms JsProof.Test262.BufferTarget.Read.largeValue
#print axioms JsProof.Test262.BufferTarget.Read.largeLength
#print axioms JsProof.Test262.BufferTarget.Read.withOptions
#print axioms JsProof.Test262.BufferTarget.parse
#print axioms JsProof.Test262.BufferTarget.succeeds
#print axioms JsProof.Test262.BufferTarget.check
#print axioms JsProof.Test262.BufferTarget.Effects
#print axioms JsProof.Test262.BufferTarget.succeeds_iff
#print axioms JsProof.Test262.BufferTarget.check_iff
#print axioms JsProof.Test262.BufferTarget.Pass
#print axioms JsProof.Test262.BufferTarget.pass_both
#print axioms JsProof.Test262.BufferTarget.pass_sloppy
#print axioms JsProof.Test262.BufferTarget.pass_strict
#print axioms JsProof.Test262.BufferTarget.replay
#print axioms JsProof.Test262.BufferTarget.Runs.uniform
#print axioms JsProof.Test262.BufferTarget.approved
#print axioms JsProof.Test262.BufferTarget.Verified
#print axioms JsProof.Test262.BufferTarget.verified
#print axioms JsProof.Test262.BufferTarget.Verified.replay
