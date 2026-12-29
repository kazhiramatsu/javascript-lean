import Test262NumericMixed
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.NumericMixed.Tests

open JsProof.Values


def sample : Program := ⟨true,[[49],[50],[51],[52]],[[49],[50],[51],[52]]⟩

example : start 3 9 = 2 := by kernel_rfl
example : start 36 9 = 27 := by kernel_rfl
example : result sample 3 1 = some ⟨[45,49,50],5,9⟩ := by kernel_rfl
example : result sample 3 0 = some ⟨[43,50],2,3⟩ := by kernel_rfl
example : result sample 3 2 = some ⟨[43,49,50],5,9⟩ := by kernel_rfl
example : attempt sample 5 4 = true := by kernel_rfl
example : attempt sample 6 4 = false := by kernel_rfl
example : attempt { sample with odd := [[49],[49]] } 3 1 = false := by kernel_rfl
example : fits ⟨[],0,2^52⟩ 4 2 2 = false := by kernel_rfl
example : fits ⟨[],2^53,1⟩ 3 2 2 = false := by kernel_rfl
example : result sample 3 10 = none := by kernel_rfl

def read (s : String) := ((lex s).toOption.bind parse).map (fun p => (p.signedInput,attempt p 5 4))
example : read "var R_digit1=[\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\",\"a\",\"b\",\"c\",\"d\",\"e\",\"f\",\"g\",\"h\",\"i\",\"j\",\"k\",\"l\",\"m\",\"n\",\"o\",\"p\",\"q\",\"r\",\"s\",\"t\",\"u\",\"v\",\"w\",\"x\",\"y\",\"z\"]; var R_digit2=[\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\",\"A\",\"B\",\"C\",\"D\",\"E\",\"F\",\"G\",\"H\",\"I\",\"J\",\"K\",\"L\",\"M\",\"N\",\"O\",\"P\",\"Q\",\"R\",\"S\",\"T\",\"U\",\"V\",\"W\",\"X\",\"Y\",\"Z\"]; for(var i=2;i<=36;i++){for(var j=0;j<10;j++){var str=\"+\"; var sign=1; if(j%2!==0){str=\"-\";sign=-1;}var num=0;var pow=1;var k0=Math.max(2,i-j);for(var k=k0;k<=i;k++){if(k%2===0){str=str+R_digit1[k-2];}else{str=str+R_digit2[k-2];}num=num+(i+(k0-k)-1)*pow;pow=pow*i;}assert.sameValue(parseInt(str,i),num*sign,\"check synthetic table\");}}" = some (true,true) := by kernel_rfl
example : read "var R_digit1=[\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\",\"a\",\"b\",\"c\",\"d\",\"e\",\"f\",\"g\",\"h\",\"i\",\"j\",\"k\",\"l\",\"m\",\"n\",\"o\",\"p\",\"q\",\"r\",\"s\",\"t\",\"u\",\"v\",\"w\",\"x\",\"y\",\"z\"]; var R_digit2=[\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\",\"A\",\"B\",\"C\",\"D\",\"E\",\"F\",\"G\",\"H\",\"I\",\"J\",\"K\",\"L\",\"M\",\"N\",\"O\",\"P\",\"Q\",\"R\",\"S\",\"T\",\"U\",\"V\",\"W\",\"X\",\"Y\",\"Z\"]; for(var i=2;i<=36;i++){for(var j=0;j<10;j++){var str=\"\"; var num=0;var pow=1;var k0=Math.max(2,i-j);for(var k=k0;k<=i;k++){if(k%2===0){str=str+R_digit1[k-2];}else{str=str+R_digit2[k-2];}num=num+(i+(k0-k)-1)*pow;pow=pow*i;}assert.sameValue(parseInt(str,i),num,\"check synthetic table\");}}" = some (false,true) := by kernel_rfl
example : read "var R_digit1=[\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\",\"a\",\"b\",\"c\",\"d\",\"e\",\"f\",\"g\",\"h\",\"i\",\"j\",\"k\",\"l\",\"m\",\"n\",\"o\",\"p\",\"q\",\"r\",\"s\",\"t\",\"u\",\"v\",\"w\",\"x\",\"y\",\"z\"]; var R_digit2=[\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\",\"A\",\"B\",\"C\",\"D\",\"E\",\"F\",\"G\",\"H\",\"I\",\"J\",\"K\",\"L\",\"M\",\"N\",\"O\",\"P\",\"Q\",\"R\",\"S\",\"T\",\"U\",\"V\",\"W\",\"X\",\"Y\",\"Z\"]; for(var i=2;i<=36;i++){for(var j=0;j<10;j++){var str=\"\"; var num=0;var pow=1;var k0=Math.max(2,i-j);for(var k=k0;k<=i;k++){if(k%2===0){str=str+R_digit1[k-2];}else{str=str+R_digit2[k-2];}num=num+(i+(k-k0)-1)*pow;pow=pow*i;}assert.sameValue(parseInt(str,i),num,\"check synthetic table\");}}" = none := by kernel_rfl
example : read "var R_digit1=[\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\",\"a\",\"b\",\"c\",\"d\",\"e\",\"f\",\"g\",\"h\",\"i\",\"j\",\"k\",\"l\",\"m\",\"n\",\"o\",\"p\",\"q\",\"r\",\"s\",\"t\",\"u\",\"v\",\"w\",\"x\",\"y\",\"z\"]; var R_digit2=[\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\",\"A\",\"B\",\"C\",\"D\",\"E\",\"F\",\"G\",\"H\",\"I\",\"J\",\"K\",\"L\",\"M\",\"N\",\"O\",\"P\",\"Q\",\"R\",\"S\",\"T\",\"U\",\"V\",\"W\",\"X\",\"Y\",\"Z\"]; for(var i=2;i<=36;i++){for(var j=0;j<10;j++){var str=\"+\"; var sign=1; if(j%2!==0){str=\"-\";sign=-1;}var num=0;var pow=1;var k0=Math.max(2,i-j);for(var k=k0;k<=i;k++){if(k%2===0){str=str+R_digit1[k-2];}else{str=str+R_digit2[k-2];}num=num+(i+(k0-k)-1)*pow;pow=pow*i;}assert.sameValue(parseInt(str,i),num,\"check synthetic table\");}}" = none := by kernel_rfl
example : read "var R_digit1=[\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\",\"a\",\"b\",\"c\",\"d\",\"e\",\"f\",\"g\",\"h\",\"i\",\"j\",\"k\",\"l\",\"m\",\"n\",\"o\",\"p\",\"q\",\"r\",\"s\",\"t\",\"u\",\"v\",\"w\",\"x\",\"y\",\"z\"]; var R_digit2=[\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\",\"A\",\"B\",\"C\",\"D\",\"E\",\"F\",\"G\",\"H\",\"I\",\"J\",\"K\",\"L\",\"M\",\"N\",\"O\",\"P\",\"Q\",\"R\",\"S\",\"T\",\"U\",\"V\",\"W\",\"X\",\"Y\",\"Z\"]; for(var i=2;i<=36;i++){for(var j=0;j<10;j++){var str=\"\"; var num=0;var pow=1;var k0=Math.max(2,i-j);for(var k=k0;k<=i;k\n++){if(k%2===0){str=str+R_digit1[k-2];}else{str=str+R_digit2[k-2];}num=num+(i+(k0-k)-1)*pow;pow=pow*i;}assert.sameValue(parseInt(str,i),num,\"check synthetic table\");}}" = none := by kernel_rfl
example : read "var R_digit1=[\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\",\"a\",\"b\",\"c\",\"d\",\"e\",\"f\",\"g\",\"h\",\"i\",\"j\",\"k\",\"l\",\"m\",\"n\",\"o\",\"p\",\"q\",\"r\",\"s\",\"t\",\"u\",\"v\",\"w\",\"x\",\"y\",\"z\"]; var R_digit2=[\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\",\"A\",\"B\",\"C\",\"D\",\"E\",\"F\",\"G\",\"H\",\"I\",\"J\",\"K\",\"L\",\"M\",\"N\",\"O\",\"P\",\"Q\",\"R\",\"S\",\"T\",\"U\",\"V\",\"W\",\"X\",\"Y\",\"Z\"]; for(var i=2;i<=36;i++){for(var j=0;j<10;j++){var str=\"+\"; var sign=1; if(j%2!==0){str=\"-\";sign=-1;}var num=0;var pow=1;var k0=Math.max(2,j-i);for(var k=k0;k<=i;k++){if(k%2===0){str=str+R_digit1[k-2];}else{str=str+R_digit2[k-2];}num=num+(i+(k0-k)-1)*pow;pow=pow*i;}assert.sameValue(parseInt(str,i),num*sign,\"check synthetic table\");}}" = none := by kernel_rfl
example : read "var R_digit1=[\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\",\"a\",\"b\",\"c\",\"d\",\"e\",\"f\",\"g\",\"h\",\"i\",\"j\",\"k\",\"l\",\"m\",\"n\",\"o\",\"p\",\"q\",\"r\",\"s\",\"t\",\"u\",\"v\",\"w\",\"x\",\"y\",\"z\"]; var R_digit2=[\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\",\"A\",\"B\",\"C\",\"D\",\"E\",\"F\",\"G\",\"H\",\"I\",\"J\",\"K\",\"L\",\"M\",\"N\",\"O\",\"P\",\"Q\",\"R\",\"S\",\"T\",\"U\",\"V\",\"W\",\"X\",\"Y\",\"Z\"]; for(var i=2;i<=36;i++){for(var j=0;j<10;j++){var str=\"\"; var num=0;var pow=1;var k0=Math.max(2,i-j);for(var k=k0;k<i;k++){if(k%2===0){str=str+R_digit1[k-2];}else{str=str+R_digit2[k-2];}num=num+(i+(k0-k)-1)*pow;pow=pow*i;}assert.sameValue(parseInt(str,i),num,\"check synthetic table\");}}" = none := by kernel_rfl

end JsProof.Test262.NumericMixed.Tests

#print axioms JsProof.Test262.NumericMixed.Program
#print axioms JsProof.Test262.NumericMixed.neg
#print axioms JsProof.Test262.NumericMixed.mark
#print axioms JsProof.Test262.NumericMixed.difference
#print axioms JsProof.Test262.NumericMixed.start
#print axioms JsProof.Test262.NumericMixed.start_spec
#print axioms JsProof.Test262.NumericMixed.ExactInt
#print axioms JsProof.Test262.NumericMixed.ExactNat
#print axioms JsProof.Test262.NumericMixed.initialOK
#print axioms JsProof.Test262.NumericMixed.initial_exact
#print axioms JsProof.Test262.NumericMixed.term
#print axioms JsProof.Test262.NumericMixed.Store
#print axioms JsProof.Test262.NumericMixed.Store.word
#print axioms JsProof.Test262.NumericMixed.Store.advance
#print axioms JsProof.Test262.NumericMixed.fits
#print axioms JsProof.Test262.NumericMixed.exact_updates
#print axioms JsProof.Test262.NumericMixed.alphabet
#print axioms JsProof.Test262.NumericMixed.step
#print axioms JsProof.Test262.NumericMixed.Advanced
#print axioms JsProof.Test262.NumericMixed.advanced_iff
#print axioms JsProof.Test262.NumericMixed.Advanced.state
#print axioms JsProof.Test262.NumericMixed.build
#print axioms JsProof.Test262.NumericMixed.Built
#print axioms JsProof.Test262.NumericMixed.Built.unique
#print axioms JsProof.Test262.NumericMixed.built_iff
#print axioms JsProof.Test262.NumericMixed.Built.final
#print axioms JsProof.Test262.NumericMixed.seed
#print axioms JsProof.Test262.NumericMixed.result
#print axioms JsProof.Test262.NumericMixed.Finished
#print axioms JsProof.Test262.NumericMixed.result_iff
#print axioms JsProof.Test262.NumericMixed.Finished.counter
#print axioms JsProof.Test262.NumericMixed.event
#print axioms JsProof.Test262.NumericMixed.attempt
#print axioms JsProof.Test262.NumericMixed.Computed
#print axioms JsProof.Test262.NumericMixed.computed_iff
#print axioms JsProof.Test262.NumericMixed.ready
#print axioms JsProof.Test262.NumericMixed.row
#print axioms JsProof.Test262.NumericMixed.Row
#print axioms JsProof.Test262.NumericMixed.Good
#print axioms JsProof.Test262.NumericMixed.row_iff
#print axioms JsProof.Test262.NumericMixed.approved
#print axioms JsProof.Test262.NumericMixed.approved_iff
#print axioms JsProof.Test262.NumericMixed.Assumes
#print axioms JsProof.Test262.NumericMixed.exact_choice
#print axioms JsProof.Test262.NumericMixed.Called
#print axioms JsProof.Test262.NumericMixed.All
#print axioms JsProof.Test262.NumericMixed.Good.request
#print axioms JsProof.Test262.NumericMixed.calls
#print axioms JsProof.Test262.NumericMixed.discretionary
#print axioms JsProof.Test262.NumericMixed.refuses_reject
#print axioms JsProof.Test262.NumericMixed.Exit
#print axioms JsProof.Test262.NumericMixed.finish
#print axioms JsProof.Test262.NumericMixed.Executes
#print axioms JsProof.Test262.NumericMixed.effects
#print axioms JsProof.Test262.NumericMixed.unique
#print axioms JsProof.Test262.NumericMixed.chunks
#print axioms JsProof.Test262.NumericMixed.part
#print axioms JsProof.Test262.NumericMixed.assembled
#print axioms JsProof.Test262.NumericMixed.lex
#print axioms JsProof.Test262.NumericMixed.Read.introLoop
#print axioms JsProof.Test262.NumericMixed.Read.sign
#print axioms JsProof.Test262.NumericMixed.Read.initializeK
#print axioms JsProof.Test262.NumericMixed.Read.append
#print axioms JsProof.Test262.NumericMixed.Read.body
#print axioms JsProof.Test262.NumericMixed.Read.check
#print axioms JsProof.Test262.NumericMixed.parse
#print axioms JsProof.Test262.NumericMixed.Pass
#print axioms JsProof.Test262.NumericMixed.verified
#print axioms JsProof.Test262.NumericMixed.Pass.replay
