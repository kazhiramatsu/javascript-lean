import Test262BufferSurface
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.BufferSurface.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open JsProof.Objects.Buffers.Lock
open JsProof.Test262.GeneratorMeta (ascii key str num)
open BufferBrand (callee proto)
def parsed (s : String) : Option Program := do
  let .ok ts := lex s | none
  parse ts

def good (ctor : Bool) (s : String) := ((parsed s).map (approved ctor)).getD false

def get (name length setter : String) :=
  "verifyPrimordialAccessorProperty(ArrayBuffer.prototype,'immutable',{get:{name:'" ++
    name ++ "',length:" ++ length ++ "},set:" ++ setter ++
    ",},{label:'ArrayBuffer.prototype.immutable'});"
def call (fn name length : String) :=
  "verifyPrimordialCallableProperty(ArrayBuffer.prototype,'" ++ fn ++ "','" ++
    name ++ "'," ++ length ++ ");"
def ctor (fn hit error size : String) :=
  "assert(!isConstructor(ArrayBuffer.prototype." ++ fn ++ "),'ArrayBuffer.prototype." ++
  fn ++ " is not a constructor');var arrayBuffer=new ArrayBuffer(" ++ size ++
  ");assert.throws(" ++ error ++ ",function(){new arrayBuffer." ++ hit ++ "();});"
def one := "sliceToImmutable"
def two := "transferToImmutable"
def read := get "get immutable" "0" "undefined"
def missing (p : Program) (id : Nat) (name : String) : Option Bool := do
  let t ← run true p
  let node ← t.node id
  return (node.own (key name)).isNone
def getter := Program.getter (ascii "get immutable") 0
def method := Program.method .slice (ascii one) 2

example : good false read = true := by kernel_rfl
example : good true read = false := by kernel_rfl
example : good false (get "immutable" "0" "undefined") = false := by kernel_rfl
example : good false (get "get immutable" "1" "undefined") = false := by kernel_rfl
example : good false (call one one "2") = true := by kernel_rfl
example : good false (call two two "0") = true := by kernel_rfl
example : good false (call one two "2") = false := by kernel_rfl
example : good false (call two two "1") = false := by kernel_rfl
example : good true (call one one "2") = false := by kernel_rfl
example : good false (ctor one one "TypeError" "8") = false := by kernel_rfl
example : good true (ctor one one "TypeError" "5") = true := by kernel_rfl
example : good true (ctor two two "TypeError" "0") = true := by kernel_rfl
example : (reject .getter 8).isNone = true := by kernel_rfl
example : (reject .slice 65537).isNone = true := by kernel_rfl
example : missing getter proto "immutable" = some true := by kernel_rfl
example : missing getter callee "name" = some false := by kernel_rfl
example : missing getter callee "length" = some false := by kernel_rfl
example : missing method proto one = some true := by kernel_rfl
example : missing method callee "name" = some true := by kernel_rfl
example : missing method callee "length" = some true := by kernel_rfl
#guard (parsed (get "get immutable" "0" "null")).isNone
#guard (parsed (ctor one two "TypeError" "8")).isNone
#guard (parsed (ctor two two "RangeError" "8")).isNone
#guard (parsed (ctor two two "TypeError" "65537")).isNone
#guard (parsed (ctor "immutable" "immutable" "TypeError" "8")).isNone
#guard (parsed (read ++ "f();")).isNone
#guard (parsed ("var ArrayBuffer={};" ++ read)).isNone


end JsProof.Test262.BufferSurface.Tests

#print axioms JsProof.Test262.BufferSurface.data
#print axioms JsProof.Test262.BufferSurface.Final
#print axioms JsProof.Test262.BufferSurface.Probed
#print axioms JsProof.Test262.BufferSurface.data_iff
#print axioms JsProof.Test262.BufferSurface.Probed.hidden
#print axioms JsProof.Test262.BufferSurface.Probed.deleted
#print axioms JsProof.Test262.BufferSurface.names
#print axioms JsProof.Test262.BufferSurface.Names
#print axioms JsProof.Test262.BufferSurface.names_iff
#print axioms JsProof.Test262.BufferSurface.accessor
#print axioms JsProof.Test262.BufferSurface.AccessorProbe
#print axioms JsProof.Test262.BufferSurface.accessor_iff
#print axioms JsProof.Test262.BufferSurface.callable
#print axioms JsProof.Test262.BufferSurface.CallableProbe
#print axioms JsProof.Test262.BufferSurface.callable_iff
#print axioms JsProof.Test262.BufferSurface.entry
#print axioms JsProof.Test262.BufferSurface.fresh
#print axioms JsProof.Test262.BufferSurface.request
#print axioms JsProof.Test262.BufferSurface.Rejected
#print axioms JsProof.Test262.BufferSurface.reject
#print axioms JsProof.Test262.BufferSurface.reject_iff
#print axioms JsProof.Test262.BufferSurface.Program
#print axioms JsProof.Test262.BufferSurface.Program.helper
#print axioms JsProof.Test262.BufferSurface.run
#print axioms JsProof.Test262.BufferSurface.Runs
#print axioms JsProof.Test262.BufferSurface.run_iff
#print axioms JsProof.Test262.BufferSurface.Runs.uniform
#print axioms JsProof.Test262.BufferSurface.lex
#print axioms JsProof.Test262.BufferSurface.Read.prototype
#print axioms JsProof.Test262.BufferSurface.Read.get
#print axioms JsProof.Test262.BufferSurface.Read.method
#print axioms JsProof.Test262.BufferSurface.Read.prop
#print axioms JsProof.Test262.BufferSurface.Read.construct
#print axioms JsProof.Test262.BufferSurface.parse
#print axioms JsProof.Test262.BufferSurface.succeeds
#print axioms JsProof.Test262.BufferSurface.check
#print axioms JsProof.Test262.BufferSurface.Effects
#print axioms JsProof.Test262.BufferSurface.succeeds_iff
#print axioms JsProof.Test262.BufferSurface.check_iff
#print axioms JsProof.Test262.BufferSurface.approved
#print axioms JsProof.Test262.BufferSurface.Verified
#print axioms JsProof.Test262.BufferSurface.verified
#print axioms JsProof.Test262.BufferSurface.Verified.replay
