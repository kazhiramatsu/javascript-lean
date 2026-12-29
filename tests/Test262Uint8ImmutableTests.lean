import Test262Uint8Immutable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.Uint8Immutable.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open TypedImmutableGate (slots initial)
open DataViews (zeros)
open TypedArrays.Immutable (transfer)

def read (src : String) : Option Program := (lex src).toOption.bind parse
def check (src : String) := (read src).map approved
def base := "testWithAllTypedArrayConstructors((TA,makeCtorArg)=>{var calls=[];var ta=new TA(makeCtorArg([\"9\",\"0\"]));var options={get alphabet(){calls.push(\"get options.alphabet\");return undefined;},get lastChunkHandling(){calls.push(\"get options.lastChunkHandling\");return undefined;},};assert.throws(TypeError,function(){ta.setFromBase64(\"AQ==\",options);},\"no\");assert.compareArray(calls,[],\"log\");assert.compareArray(ta,new TA([\"9\",\"0\"]),\"raw\");calls=[];assert.throws(TypeError,function(){ta.setFromBase64(\"\",options);},\"no\");assert.compareArray(calls,[],\"log\");assert.compareArray(ta,new TA([\"9\",\"0\"]),\"raw\");},[Uint8Array],[\"immutable\"]);"
def hex := "testWithAllTypedArrayConstructors((TA,makeCtorArg)=>{var ta=new TA(makeCtorArg([\"9\",\"0\"]));assert.throws(TypeError,function(){ta.setFromHex(\"00\");},\"no\");assert.compareArray(ta,new TA([\"9\",\"0\"]),\"raw\");assert.throws(TypeError,function(){ta.setFromHex(\"\");},\"no\");assert.compareArray(ta,new TA([\"9\",\"0\"]),\"raw\");},[Uint8Array],[\"immutable\"]);"

example : check base = some true := by kernel_rfl
example : check hex = some true := by kernel_rfl

def locked (e : TypedArrays.Element) :=
  transfer (initial e 2 zeros) (TypedImmutableGate.full e 2 0) (TypedImmutableGate.full e 2 1)
def detached := locked .uint8
def poison : Continuation (List Nat) Unit := fun _ _ _ w s => (.normal (),w,7::s)
example : enter (slots .int8 2) (locked .int8) (.object 3) = .brand := by kernel_rfl
example : enter (slots .uint8 2) detached (.object 3) = .immutable := by kernel_rfl
example : enter (slots .uint8 2) detached (.object 1) = .next := by kernel_rfl
example : enter (slots .uint8 2) detached .undef = .brand := by kernel_rfl
example : invoke .base64 (slots .uint8 2) (.object 1) [.undef] poison detached [] =
    (.normal (),detached,[7]) := by kernel_rfl
example : invoke .hex (slots .uint8 2) (.object 3) [] poison detached [4] =
    (.typeError,detached,[4]) := by kernel_rfl

#guard (check (base.replace "=>" "\n=>")) != some true
#guard (check (hex.replace "=>" "/*\n*/=>")) != some true
#guard (check (base.replace "return undefined" "return\nundefined")) != some true
#guard (check (base.replace "options.alphabet" "options.typo")) != some true
#guard (check (base.replace "get alphabet" "get token")) != some true
#guard (check (base.replace ";calls=[];" ";")) != some true
#guard (check (base.replace ";calls=[];" ";calls[0]=3;")) != some true
#guard (check (base.replace "calls,[]" "calls,[1]")) != some true
#guard (check (base.replace "\",options" "\"")) != some true
#guard (check (base.replace "AQ==" "")) != some true
#guard (check (base.replace "TA([\"9\",\"0\"" "TA([\"9\",\"7\"")) != some true
#guard (check (hex.replace "Uint8Array" "Int8Array")) != some true
#guard (check (hex.replace "immutable" "resizable")) != some true
#guard (check (hex.replace "TypeError" "SyntaxError")) != some true
#guard (check (hex.replace "\"00\"" "\"\"")) != some true
#guard (check (hex.replace "(\"\")" "(\"1\")")) != some true
#guard (check (hex.replace "0" ">")) != some true
#guard (check (hex.replace "\"0\"" "123")) != some true
#guard (check (hex.replace "TA([\"9\"" "TA([\"7\"")) != some true
#guard (check (hex.replace "));" "));var TA;")) != some true
#guard (check (hex.replace "\"]);" "\"]);evil();")) != some true
#guard (check (hex.replace "\"9\"" "\"12\"")) == some false
#guard (check (hex.replace "\"9\"" "\"9e0\"")) == some false
#guard (check (hex.replace "\"9\"" "\"x\"")) == some false


end JsProof.Test262.Uint8Immutable.Tests

#print axioms JsProof.Test262.Uint8Immutable.Kind
#print axioms JsProof.Test262.Uint8Immutable.Kind.method
#print axioms JsProof.Test262.Uint8Immutable.Entry
#print axioms JsProof.Test262.Uint8Immutable.enter
#print axioms JsProof.Test262.Uint8Immutable.entered
#print axioms JsProof.Test262.Uint8Immutable.Continuation
#print axioms JsProof.Test262.Uint8Immutable.invoke
#print axioms JsProof.Test262.Uint8Immutable.immutable_first
#print axioms JsProof.Test262.Uint8Immutable.mutable_enter
#print axioms JsProof.Test262.Uint8Immutable.blocked
#print axioms JsProof.Test262.Uint8Immutable.Probe
#print axioms JsProof.Test262.Uint8Immutable.Program
#print axioms JsProof.Test262.Uint8Immutable.Kind.arguments
#print axioms JsProof.Test262.Uint8Immutable.dispatch
#print axioms JsProof.Test262.Uint8Immutable.lookup
#print axioms JsProof.Test262.Uint8Immutable.legal
#print axioms JsProof.Test262.Uint8Immutable.Tested
#print axioms JsProof.Test262.Uint8Immutable.Ran
#print axioms JsProof.Test262.Uint8Immutable.Runs
#print axioms JsProof.Test262.Uint8Immutable.tested
#print axioms JsProof.Test262.Uint8Immutable.approved
#print axioms JsProof.Test262.Uint8Immutable.approved_iff
#print axioms JsProof.Test262.Uint8Immutable.Read.setup
#print axioms JsProof.Test262.Uint8Immutable.Read.getters
#print axioms JsProof.Test262.Uint8Immutable.Read.variant
#print axioms JsProof.Test262.Uint8Immutable.Read.endCheck
#print axioms JsProof.Test262.Uint8Immutable.Read.probe
#print axioms JsProof.Test262.Uint8Immutable.Read.header
#print axioms JsProof.Test262.Uint8Immutable.Read.footer
#print axioms JsProof.Test262.Uint8Immutable.lex
#print axioms JsProof.Test262.Uint8Immutable.parse
#print axioms JsProof.Test262.Uint8Immutable.Pass
#print axioms JsProof.Test262.Uint8Immutable.verified
#print axioms JsProof.Test262.Uint8Immutable.Pass.replay
#print axioms JsProof.Test262.Uint8Immutable.Pass.unchanged
