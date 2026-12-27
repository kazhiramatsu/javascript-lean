import Test262ClassDescriptor
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassDescriptor.parse
#print axioms JsProof.Test262.ClassDescriptor.Program.both
#print axioms JsProof.Test262.ClassDescriptor.Program.helpers
#print axioms JsProof.Test262.ClassDescriptor.bind_iff
#print axioms JsProof.Test262.ClassDescriptor.install_iff
#print axioms JsProof.Test262.ClassDescriptor.Installed.count
#print axioms JsProof.Test262.ClassDescriptor.declare_iff
#print axioms JsProof.Test262.ClassDescriptor.dispatched
#print axioms JsProof.Test262.ClassDescriptor.cell_setter
#print axioms JsProof.Test262.ClassDescriptor.cell_getter
#print axioms JsProof.Test262.ClassDescriptor.constant_ok
#print axioms JsProof.Test262.ClassDescriptor.super_receiver

#print axioms JsProof.Test262.ClassDescriptor.created_iff
#print axioms JsProof.Test262.ClassDescriptor.fresh_iff
#print axioms JsProof.Test262.ClassDescriptor.base_iff
#print axioms JsProof.Test262.ClassDescriptor.resolve_iff
#print axioms JsProof.Test262.ClassDescriptor.normal_iff
#print axioms JsProof.Test262.ClassDescriptor.finish_iff
#print axioms JsProof.Test262.ClassDescriptor.eval_iff
#print axioms JsProof.Test262.ClassDescriptor.snapshot_iff
#print axioms JsProof.Test262.ClassDescriptor.hidden
#print axioms JsProof.Test262.ClassDescriptor.verify_iff
#print axioms JsProof.Test262.ClassDescriptor.read_iff
#print axioms JsProof.Test262.ClassDescriptor.observe_iff
#print axioms JsProof.Test262.ClassDescriptor.checked_iff
#print axioms JsProof.Test262.ClassDescriptor.probe_iff
#print axioms JsProof.Test262.ClassDescriptor.inspected_iff
#print axioms JsProof.Test262.ClassDescriptor.retained
#print axioms JsProof.Test262.ClassDescriptor.step_iff
#print axioms JsProof.Test262.ClassDescriptor.steps_iff
#print axioms JsProof.Test262.ClassDescriptor.accept_iff
#print axioms JsProof.Test262.ClassDescriptor.passBoth

def accepted (helpers : Bool) (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any (Program.accept helpers)
  | _ => false

def localCheck (what : String) :=
  "function assertAccessorDescriptor(object,name){var descr=" ++
  "Object.getOwnPropertyDescriptor(object,name);" ++ what ++ "}"

def probeBoth :=
  "verifyProperty(object,name,{enumerable:false,configurable:true,});"

def checkGet :=
  "assert.sameValue(typeof descr.get,'function');" ++
  "assert.sameValue('prototype' in descr.get,false,'getter');"

def checkSet :=
  "assert.sameValue(typeof descr.set,'function');" ++
  "assert.sameValue('prototype' in descr.set,false,'setter');"

def inspectX := "assertAccessorDescriptor(C.prototype,'x');"

def cells (target value : String) :=
  localCheck (checkSet ++ checkGet ++ "assert.sameValue(descr.enumerable,false);") ++
  "class C {constructor(x){this._x=x;}set x(v){" ++ target ++ "=v;}" ++
  "get x(){return this._x;}}" ++ inspectX ++
  "var c=new C(6);assert.sameValue(c.x,6);c.x=7;assert.sameValue(c._x," ++ value ++ ");"

def deletions (name : String) :=
  localCheck (probeBoth ++ checkGet ++ "assert.sameValue(descr.set,undefined);") ++
  "class C{get x(){return 7;}}assert.sameValue(new C().x,7);" ++
  "assertAccessorDescriptor(C.prototype,'" ++ name ++ "');"

def storeX (slot : String) :=
  localCheck (probeBoth ++ checkSet ++ "assert.sameValue(descr.get,undefined);") ++
  "var x,staticX,y,staticY;class C{static set x(v){y=v;}}" ++
  "assert.sameValue(C.x=6,6);assert.sameValue(" ++ slot ++ ",6);" ++
  "assertAccessorDescriptor(C,'x');"

def related (invocation : String) :=
  localCheck ("assert.sameValue(descr.writable,true);" ++
    "assert.sameValue(typeof descr.value,'function');") ++
  "class B{static 2(){return 6;} get 3(){return this._x;}}" ++
  "assertAccessorDescriptor(B,'2');class C extends B{" ++
  "static 4(){return super[2]" ++ invocation ++ ";}get 5(){return super[3];}}" ++
  "var c=new C(4);c._x=5;assert.sameValue(c[5],5);assert.sameValue(C[4](),6);"

def ordinary (expect line : String) :=
  localCheck ("assert.sameValue('prototype' in descr.value," ++ expect ++ ");" ++
    "assert.sameValue(descr.configurable,true);") ++
  "class C{method2(){return" ++ line ++ "7;}}" ++
  "assertAccessorDescriptor(C.prototype,'method2');assert.sameValue(new C().method2(),7);"

theorem backing : accepted false (cells "this._x" "7") = true := by kernel_rfl
theorem wrong_value : accepted false (cells "this._x" "6") = false := by kernel_rfl
theorem wrong_target : accepted false (cells "y" "7") = false := by kernel_rfl
theorem no_helper : accepted true (cells "this._x" "7") = false := by kernel_rfl
theorem probe_get : accepted true (deletions "x") = true := by kernel_rfl
theorem missing : accepted true (deletions "y") = false := by kernel_rfl
theorem not_restored : accepted true (deletions "x" ++ inspectX) = false := by kernel_rfl
theorem need_helper : accepted false (deletions "x") = false := by kernel_rfl
theorem probe_set : accepted true (storeX "y") = true := by kernel_rfl
theorem slot_mismatch : accepted true (storeX "x") = false := by kernel_rfl
theorem receiver : accepted false (related "()") = true := by kernel_rfl
theorem uncalled : accepted false (related "") = false := by kernel_rfl
theorem method : accepted false (ordinary "false" " ") = true := by kernel_rfl
theorem own_proto : accepted false (ordinary "true" " ") = false := by kernel_rfl
theorem asi : accepted false (ordinary "false" "\n") = false := by kernel_rfl
theorem bad_tail : accepted false (ordinary "false" " " ++ "C.x;") = false := by kernel_rfl
end JsProof.Test262.ClassDescriptor
