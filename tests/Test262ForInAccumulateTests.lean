import Test262ForInAccumulate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForInAccumulate.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false

def rowData : Row := ⟨4,3,2,1⟩

def data : Matrix := ⟨rowData,rowData,rowData,rowData⟩

def words := [GeneratorMeta.ascii "aa4ab3",GeneratorMeta.ascii "bb3",
  GeneratorMeta.ascii "cc2",GeneratorMeta.ascii "dc2dd1"]

example : check ⟨.grid false data,.contains .bitAnd words none⟩ = true := by kernel_rfl
example : check ⟨.erasing true,.either [99] [97]⟩ = false := by kernel_rfl
example : check ⟨.grid true data,.contains .bitAnd [[100,100,52]] none⟩ = false := by kernel_rfl
example : check ⟨.erasing false,.either (GeneratorMeta.ascii "aa1ca3") []⟩ = true := by kernel_rfl
example : check ⟨.erasing true,.contains .short words none⟩ = false := by kernel_rfl

def built (own : String) :=
  "var __accum;function FACTORY(){this.prop=4;this.hint='" ++ own ++ "'};" ++
  "FACTORY.prototype={feat:3,hint:'x'};var __instance=new FACTORY;__accum='';" ++
  "for(var key in __instance){__accum+=(key+__instance[key]);}" ++
  "if(!((__accum.indexOf('prop4')!==-1)&&(__accum.indexOf('feat3')!==-1)&&" ++
  "(__accum.indexOf('hintQ')!==-1))){throw new Test262Error('bad');}" ++
  "if(__accum.indexOf('hintx')!==-1){throw new Test262Error('x'+__accum.indexOf('hintx'));}"

example : accepted (built "Q") = true := by kernel_rfl
example : accepted (built "Qhintx") = false := by kernel_rfl
example : accepted (built "Q" ++ "x;") = false := by kernel_rfl

def eraseScript (input : String) :=
  "var __obj,__accum;__obj=Object.create(null);__obj.aa=1;__obj.ba=2;__obj.ca=3;" ++
  "__accum='';for(var __key in __obj){erasator_T_1000(__obj,'b');" ++
  "__accum+=(__key+__obj[__key]);}" ++
  "assert(__accum==='no'||__accum==='aa1ca3',\"Unexpected value: '\"+__accum+\"'\");" ++
  "function erasator_T_1000(hash_map,charactr){for(var key in hash_map){" ++
  "if(key.indexOf(charactr)===0){delete hash_map[" ++ input ++ "];};}}"

example : accepted (eraseScript "key") = true := by kernel_rfl
example : accepted (eraseScript "__key") = false := by kernel_rfl
example : accepted (eraseScript "key" ++ "__obj.x=0;") = false := by kernel_rfl

end JsProof.Test262.ForInAccumulate.Tests

#print axioms JsProof.Test262.ForInAccumulate.aa
#print axioms JsProof.Test262.ForInAccumulate.ba
#print axioms JsProof.Test262.ForInAccumulate.ca
#print axioms JsProof.Test262.ForInAccumulate.letter
#print axioms JsProof.Test262.ForInAccumulate.startsAtZero
#print axioms JsProof.Test262.ForInAccumulate.startsAtZero_iff
#print axioms JsProof.Test262.ForInAccumulate.deleteKey
#print axioms JsProof.Test262.ForInAccumulate.erase
#print axioms JsProof.Test262.ForInAccumulate.deleting
#print axioms JsProof.Test262.ForInAccumulate.original
#print axioms JsProof.Test262.ForInAccumulate.before
#print axioms JsProof.Test262.ForInAccumulate.reduced
#print axioms JsProof.Test262.ForInAccumulate.setup
#print axioms JsProof.Test262.ForInAccumulate.prepared
#print axioms JsProof.Test262.ForInAccumulate.removal
#print axioms JsProof.Test262.ForInAccumulate.first_call
#print axioms JsProof.Test262.ForInAccumulate.later_call
#print axioms JsProof.Test262.ForInAccumulate.pending
#print axioms JsProof.Test262.ForInAccumulate.until_removal
#print axioms JsProof.Test262.ForInAccumulate.Remaining
#print axioms JsProof.Test262.ForInAccumulate.visible_after
#print axioms JsProof.Test262.ForInAccumulate.ca_only
#print axioms JsProof.Test262.ForInAccumulate.ca_fresh
#print axioms JsProof.Test262.ForInAccumulate.all_orders
#print axioms JsProof.Test262.ForInAccumulate.appended
#print axioms JsProof.Test262.ForInAccumulate.afterFirst
#print axioms JsProof.Test262.ForInAccumulate.complete
#print axioms JsProof.Test262.ForInAccumulate.final
#print axioms JsProof.Test262.ForInAccumulate.written
#print axioms JsProof.Test262.ForInAccumulate.executed
#print axioms JsProof.Test262.ForInAccumulate.result_all_orders
#print axioms JsProof.Test262.ForInAccumulate.emitted
#print axioms JsProof.Test262.ForInAccumulate.Four
#print axioms JsProof.Test262.ForInAccumulate.Row
#print axioms JsProof.Test262.ForInAccumulate.Matrix
#print axioms JsProof.Test262.ForInAccumulate.node
#print axioms JsProof.Test262.ForInAccumulate.matrix
#print axioms JsProof.Test262.ForInAccumulate.nested
#print axioms JsProof.Test262.ForInAccumulate.still_reads
#print axioms JsProof.Test262.ForInAccumulate.inner
#print axioms JsProof.Test262.ForInAccumulate.Fields
#print axioms JsProof.Test262.ForInAccumulate.prototype
#print axioms JsProof.Test262.ForInAccumulate.constructor
#print axioms JsProof.Test262.ForInAccumulate.base
#print axioms JsProof.Test262.ForInAccumulate.build
#print axioms JsProof.Test262.ForInAccumulate.instanceObject
#print axioms JsProof.Test262.ForInAccumulate.updated
#print axioms JsProof.Test262.ForInAccumulate.factory
#print axioms JsProof.Test262.ForInAccumulate.initialized
#print axioms JsProof.Test262.ForInAccumulate.shadow
#print axioms JsProof.Test262.ForInAccumulate.factoryHeap
#print axioms JsProof.Test262.ForInAccumulate.own_first
#print axioms JsProof.Test262.ForInAccumulate.Guard
#print axioms JsProof.Test262.ForInAccumulate.absent
#print axioms JsProof.Test262.ForInAccumulate.Missing
#print axioms JsProof.Test262.ForInAccumulate.absent_iff
#print axioms JsProof.Test262.ForInAccumulate.Guard.check
#print axioms JsProof.Test262.ForInAccumulate.Guard.Holds
#print axioms JsProof.Test262.ForInAccumulate.guard_iff
#print axioms JsProof.Test262.ForInAccumulate.Task
#print axioms JsProof.Test262.ForInAccumulate.initial
#print axioms JsProof.Test262.ForInAccumulate.body
#print axioms JsProof.Test262.ForInAccumulate.Program
#print axioms JsProof.Test262.ForInAccumulate.execute
#print axioms JsProof.Test262.ForInAccumulate.check
#print axioms JsProof.Test262.ForInAccumulate.Stable
#print axioms JsProof.Test262.ForInAccumulate.stable
#print axioms JsProof.Test262.ForInAccumulate.Observed
#print axioms JsProof.Test262.ForInAccumulate.check_iff
#print axioms JsProof.Test262.ForInAccumulate.erase_check
#print axioms JsProof.Test262.ForInAccumulate.cell
#print axioms JsProof.Test262.ForInAccumulate.row
#print axioms JsProof.Test262.ForInAccumulate.readMatrix
#print axioms JsProof.Test262.ForInAccumulate.beginLoop
#print axioms JsProof.Test262.ForInAccumulate.grid
#print axioms JsProof.Test262.ForInAccumulate.forbidden
#print axioms JsProof.Test262.ForInAccumulate.ctor
#print axioms JsProof.Test262.ForInAccumulate.nullHolder
#print axioms JsProof.Test262.ForInAccumulate.literalHolder
#print axioms JsProof.Test262.ForInAccumulate.helper
#print axioms JsProof.Test262.ForInAccumulate.erasedCheck
#print axioms JsProof.Test262.ForInAccumulate.eraseCase
#print axioms JsProof.Test262.ForInAccumulate.parse
#print axioms JsProof.Test262.ForInAccumulate.lex
#print axioms JsProof.Test262.ForInAccumulate.Pass
#print axioms JsProof.Test262.ForInAccumulate.pass_both
#print axioms JsProof.Test262.ForInAccumulate.replay
