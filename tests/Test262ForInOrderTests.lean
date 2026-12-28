import Test262ForInOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForInOrder.Tests
open GeneratorMeta (ascii key num str)

def verify (src : String) : Bool :=
  match AsyncFromSync.lexAll src with
  | .ok ts => (parse ts).any check
  | .error _ => false

def part1 := "var obj={};obj.a=5;obj.b='b';Object.defineProperty(obj,'a',{value:7});" ++
  "var objKeys=[];for(var objKey in obj){objKeys.push(objKey);}" ++
  "assert.compareArray(objKeys,['a','b']);"

def part2 (sep expected : String) := "var arr=[];Object.defineProperty(arr,'a',{" ++
  "get:function(){},enumerable:true,configurable:true,})" ++ sep ++ "arr.b=4;" ++
  "Object.defineProperty(arr,'a',{get:function(){},});var arrKeys=[];" ++
  "for(var arrKey in arr){arrKeys.push(arrKey);}assert.compareArray(arrKeys,[" ++ expected ++ "]);"

theorem asi : verify (part1 ++ part2 "/*\n*/" "'a','b'") = true := by kernel_rfl

theorem second_order : verify (part1 ++ part2 ";" "'b','a'") = false := by kernel_rfl

theorem joined : verify (part1 ++ part2 " " "'a','b'") = false := by kernel_rfl

theorem incomplete : verify part1 = false := by kernel_rfl

def rows (name : String) := "var o={p1:1,p2:2,p3:3};var keys=[];for(var key in o){" ++
  "if(key==='p1'){o.p4=7;}keys.push(key);}assert.compareArray(keys,['p1','p2'," ++ name ++ "]);"

theorem new_key : verify (rows "'p3'") = true := by kernel_rfl

theorem fresh_not_read : verify (rows "'p3','p4'") = false := by kernel_rfl

def byIndex (final : String) := "var o={p1:1,p2:2,p3:3};o.p4=4;o[9]=9;o[6]=6;o[7]=7;" ++
  "delete o.p1;delete o.p3;o.p1=11;var keys=[];for(var key in o){keys.push(key);}" ++
  "assert.compareArray(keys,['6','7','9','p2','p4','" ++ final ++ "']);"

theorem index_order : verify (byIndex "p1") = true := by kernel_rfl

theorem deleted : verify (byIndex "p3") = false := by kernel_rfl

def child (attr result : String) := "var proto={p2:4};var o=Object.create(proto,{" ++
  "'p1':{value:1,enumerable:true},'p2':{value:2,enumerable:" ++ attr ++ "}});" ++
  "var keys=[];for(var key in o){keys.push(key);}assert.compareArray(keys,[" ++ result ++ "]);"

theorem hidden : verify (child "false" "'p1'") = true := by kernel_rfl

theorem hidden_shadow : verify (child "false" "'p1','p2'") = false := by kernel_rfl

theorem visible : verify (child "true" "'p1','p2'") = true := by kernel_rfl

theorem repeated : verify (child "true" "'p1','p2','p2'") = false := by kernel_rfl

theorem accessor_only :
    (Objects.Properties.define {properties := [(key "a",.accessor (some 3) none true true)]}
      (key "a") {getter := some (some 4)}).bind (fun o => o.own (key "a")) =
      some (.accessor (some 4) none true true) := by kernel_rfl

end JsProof.Test262.ForInOrder.Tests

#print axioms JsProof.Test262.ForInOrder.Label
#print axioms JsProof.Test262.ForInOrder.Label.variable
#print axioms JsProof.Test262.ForInOrder.Label.output
#print axioms JsProof.Test262.ForInOrder.Label.current
#print axioms JsProof.Test262.ForInOrder.Change
#print axioms JsProof.Test262.ForInOrder.Entries
#print axioms JsProof.Test262.ForInOrder.Plan
#print axioms JsProof.Test262.ForInOrder.literal
#print axioms JsProof.Test262.ForInOrder.initial
#print axioms JsProof.Test262.ForInOrder.inert
#print axioms JsProof.Test262.ForInOrder.write
#print axioms JsProof.Test262.ForInOrder.change
#print axioms JsProof.Test262.ForInOrder.applyAll
#print axioms JsProof.Test262.ForInOrder.setup
#print axioms JsProof.Test262.ForInOrder.act
#print axioms JsProof.Test262.ForInOrder.evaluate
#print axioms JsProof.Test262.ForInOrder.literal_unique
#print axioms JsProof.Test262.ForInOrder.redefine
#print axioms JsProof.Test262.ForInOrder.reinsert
#print axioms JsProof.Test262.ForInOrder.Prepared
#print axioms JsProof.Test262.ForInOrder.written
#print axioms JsProof.Test262.ForInOrder.Prepared.computes
#print axioms JsProof.Test262.ForInOrder.prepared_iff
#print axioms JsProof.Test262.ForInOrder.witness
#print axioms JsProof.Test262.ForInOrder.member
#print axioms JsProof.Test262.ForInOrder.property_iff
#print axioms JsProof.Test262.ForInOrder.no_symbol
#print axioms JsProof.Test262.ForInOrder.seed
#print axioms JsProof.Test262.ForInOrder.addition
#print axioms JsProof.Test262.ForInOrder.first
#print axioms JsProof.Test262.ForInOrder.tail
#print axioms JsProof.Test262.ForInOrder.afterFirst
#print axioms JsProof.Test262.ForInOrder.before
#print axioms JsProof.Test262.ForInOrder.owner
#print axioms JsProof.Test262.ForInOrder.inserted
#print axioms JsProof.Test262.ForInOrder.plain
#print axioms JsProof.Test262.ForInOrder.own_keys
#print axioms JsProof.Test262.ForInOrder.changed_once
#print axioms JsProof.Test262.ForInOrder.changed_state
#print axioms JsProof.Test262.ForInOrder.push
#print axioms JsProof.Test262.ForInOrder.append_trace
#print axioms JsProof.Test262.ForInOrder.compare
#print axioms JsProof.Test262.ForInOrder.compare_iff
#print axioms JsProof.Test262.ForInOrder.compareArray
#print axioms JsProof.Test262.ForInOrder.compared
#print axioms JsProof.Test262.ForInOrder.Trial
#print axioms JsProof.Test262.ForInOrder.Trial.check
#print axioms JsProof.Test262.ForInOrder.Trial.Executed
#print axioms JsProof.Test262.ForInOrder.Trial.check_iff
#print axioms JsProof.Test262.ForInOrder.Trial.Executed.history
#print axioms JsProof.Test262.ForInOrder.Program
#print axioms JsProof.Test262.ForInOrder.Program.all
#print axioms JsProof.Test262.ForInOrder.check
#print axioms JsProof.Test262.ForInOrder.check_iff
#print axioms JsProof.Test262.ForInOrder.scalar
#print axioms JsProof.Test262.ForInOrder.bindVar
#print axioms JsProof.Test262.ForInOrder.dotted
#print axioms JsProof.Test262.ForInOrder.values
#print axioms JsProof.Test262.ForInOrder.header
#print axioms JsProof.Test262.ForInOrder.body
#print axioms JsProof.Test262.ForInOrder.simple
#print axioms JsProof.Test262.ForInOrder.define
#print axioms JsProof.Test262.ForInOrder.getter
#print axioms JsProof.Test262.ForInOrder.dataPart
#print axioms JsProof.Test262.ForInOrder.arrayPart
#print axioms JsProof.Test262.ForInOrder.pair
#print axioms JsProof.Test262.ForInOrder.field
#print axioms JsProof.Test262.ForInOrder.root
#print axioms JsProof.Test262.ForInOrder.prototype
#print axioms JsProof.Test262.ForInOrder.descriptor
#print axioms JsProof.Test262.ForInOrder.shadow
#print axioms JsProof.Test262.ForInOrder.inheritFrom
#print axioms JsProof.Test262.ForInOrder.delayed
#print axioms JsProof.Test262.ForInOrder.indexed
#print axioms JsProof.Test262.ForInOrder.remove
#print axioms JsProof.Test262.ForInOrder.reordered
#print axioms JsProof.Test262.ForInOrder.parse
#print axioms JsProof.Test262.ForInOrder.insert_result
#print axioms JsProof.Test262.ForInOrder.Pass
#print axioms JsProof.Test262.ForInOrder.pass_both
#print axioms JsProof.Test262.ForInOrder.checked
#print axioms JsProof.Test262.ForInOrder.replay
#print axioms JsProof.Test262.ForInOrder.Tests.asi
#print axioms JsProof.Test262.ForInOrder.Tests.second_order
#print axioms JsProof.Test262.ForInOrder.Tests.joined
#print axioms JsProof.Test262.ForInOrder.Tests.incomplete
#print axioms JsProof.Test262.ForInOrder.Tests.new_key
#print axioms JsProof.Test262.ForInOrder.Tests.fresh_not_read
#print axioms JsProof.Test262.ForInOrder.Tests.index_order
#print axioms JsProof.Test262.ForInOrder.Tests.deleted
#print axioms JsProof.Test262.ForInOrder.Tests.hidden
#print axioms JsProof.Test262.ForInOrder.Tests.hidden_shadow
#print axioms JsProof.Test262.ForInOrder.Tests.visible
#print axioms JsProof.Test262.ForInOrder.Tests.repeated
#print axioms JsProof.Test262.ForInOrder.Tests.accessor_only
