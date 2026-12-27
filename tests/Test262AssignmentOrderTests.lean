import Test262AssignmentOrder
import Test262Reflexivity

/-!
Synthetic label permutations distinguish key evaluation from key
conversion, early exhaustion, the variable fallback and modes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
#print axioms JsProof.Test262.AssignmentOrder.lexAll
#print axioms JsProof.Test262.AssignmentOrder.parse
#print axioms JsProof.Test262.AssignmentOrder.Program.both
#print axioms JsProof.Test262.AssignmentOrder.Program.withScope
#print axioms JsProof.Test262.AssignmentOrder.push_iff
#print axioms JsProof.Test262.AssignmentOrder.Pushed.length_and_slot
#print axioms JsProof.Test262.AssignmentOrder.slots_iff
#print axioms JsProof.Test262.AssignmentOrder.compare_iff
#print axioms JsProof.Test262.AssignmentOrder.dispatch_iff
#print axioms JsProof.Test262.AssignmentOrder.call_logged
#print axioms JsProof.Test262.AssignmentOrder.step_iff
#print axioms JsProof.Test262.AssignmentOrder.get_done_only
#print axioms JsProof.Test262.AssignmentOrder.missing_binding
#print axioms JsProof.Test262.AssignmentOrder.read_iff
#print axioms JsProof.Test262.AssignmentOrder.execute_iff
#print axioms JsProof.Test262.AssignmentOrder.Ordered.key_after_read
#print axioms JsProof.Test262.AssignmentOrder.toString_only
#print axioms JsProof.Test262.AssignmentOrder.write_invokes_setter
#print axioms JsProof.Test262.AssignmentOrder.run_iff
#print axioms JsProof.Test262.AssignmentOrder.check_iff
#print axioms JsProof.Test262.AssignmentOrder.Passed.unique
#print axioms JsProof.Test262.AssignmentOrder.pass
#print axioms JsProof.Test262.AssignmentOrder.passBoth
#print axioms JsProof.Test262.AssignmentOrder.passWith
#print axioms JsProof.Test262.AssignmentOrder.no_strict_with

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

def compare (s : String) := "assert.compareArray(log,[" ++ s ++ ",]);"
def sourceKey := "function sourceKey(){log.push('s');return {toString:function(){" ++
  "log.push('p');return 'p';}};}"
def targetKey := "function targetKey(){log.push('k');return {toString:function(){" ++
  "log.push('q');return 'q';}};}"
def callback (reassign : String) := "function target(){log.push('b');return " ++ reassign ++
  "{set q(v){log.push('w');}};}"
def keyedCase (labels : String) := "var log=[];function source(){log.push('x');" ++
  "return {get p(){log.push('r');}};}" ++ callback "" ++ sourceKey ++ targetKey ++
  "({[sourceKey()]:target()[targetKey()]}=source());" ++ compare labels

def iterCase (labels : String) := "var log=[];function source(){log.push('x');" ++
  "var iterator={next:function(){log.push('n');return {get done(){log.push('d');return true;}," ++
  "get value(){log.push('v');}};}};var source={};source[Symbol.iterator]=function(){" ++
  "log.push('i');return iterator;};return source;}" ++ callback "target=" ++ targetKey ++
  "([target()[targetKey()]]=source());" ++ compare labels

def envCase (labels : String) := "var log=[];var targetKey={toString:()=>{log.push('q');return 'q';}};" ++
  "var sourceKey={toString:()=>{log.push('p');return 'p';}};var source={get p(){log.push('r');" ++
  "return undefined;}};var target={set q(v){log.push('w');},};var env=new Proxy({}," ++
  "{has(t,pk){log.push('!'+pk);}});var defaultValue=13;with(env){" ++
  "({[sourceKey]:target[targetKey]=defaultValue}=source);}" ++ compare labels

def order := "'x','s','p','b','k','r','q','w'"
def iter := "'x','i','b','k','n','d','q','w'"
def env := "'!source','!sourceKey','p','!target','!targetKey','r','!defaultValue','q','w'"

theorem keys : accepted (keyedCase order) Program.both = true := by kernel_rfl
theorem early : accepted (keyedCase "'x','s','p','b','k','q','r','w'") Program.both = false := by kernel_rfl
theorem exhausted : accepted (iterCase iter) Program.both = true := by kernel_rfl
theorem extra_get : accepted (iterCase "'x','i','b','k','n','d','v','q','w'") Program.both = false := by kernel_rfl
theorem proxy : accepted (envCase env) Program.withScope = true := by kernel_rfl
theorem strict_early_error : accepted (envCase env) (Program.check true) = false := by kernel_rfl
theorem incomplete : accepted (envCase "'!source','!sourceKey','p','!target','!targetKey','r','q','w'")
    Program.withScope = false := by kernel_rfl
theorem wrong_mode : accepted (keyedCase order) Program.withScope = false := by kernel_rfl
theorem trailing_code : accepted (keyedCase order ++ "log.push('tail');") Program.both = false := by kernel_rfl
end JsProof.Test262.AssignmentOrder
