import Test262ClassFieldKeys
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassFieldKeys.parse
#print axioms JsProof.Test262.ClassFieldKeys.Program.both
#print axioms JsProof.Test262.ClassFieldKeys.Program.helpers
#print axioms JsProof.Test262.ClassFieldKeys.symbol_fresh
#print axioms JsProof.Test262.ClassFieldKeys.object_symbols
#print axioms JsProof.Test262.ClassFieldKeys.converted

#print axioms JsProof.Test262.ClassFieldKeys.conversion_throw

#print axioms JsProof.Test262.ClassFieldKeys.captures

#print axioms JsProof.Test262.ClassFieldKeys.ordered
#print axioms JsProof.Test262.ClassFieldKeys.never_string
#print axioms JsProof.Test262.ClassFieldKeys.precedence
#print axioms JsProof.Test262.ClassFieldKeys.tested
#print axioms JsProof.Test262.ClassFieldKeys.symbol_not_enumerated
#print axioms JsProof.Test262.ClassFieldKeys.missing_iff
#print axioms JsProof.Test262.ClassFieldKeys.probe_iff
#print axioms JsProof.Test262.ClassFieldKeys.Verified.removed
#print axioms JsProof.Test262.ClassFieldKeys.checks_iff
#print axioms JsProof.Test262.ClassFieldKeys.Checked.locals
#print axioms JsProof.Test262.ClassFieldKeys.index
#print axioms JsProof.Test262.ClassFieldKeys.compared
#print axioms JsProof.Test262.ClassFieldKeys.finish_iff
#print axioms JsProof.Test262.ClassFieldKeys.realized_iff
#print axioms JsProof.Test262.ClassFieldKeys.run_iff
#print axioms JsProof.Test262.ClassFieldKeys.Passed.unique
#print axioms JsProof.Test262.ClassFieldKeys.accept_iff
#print axioms JsProof.Test262.ClassFieldKeys.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def logged (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.helpers
  | _ => false

def check (k v : String) :=
  "assert(!Object.prototype.hasOwnProperty.call(C.prototype," ++ k ++ "));" ++
  "assert(!Object.prototype.hasOwnProperty.call(C," ++ k ++ "));" ++
  "verifyProperty(c," ++ k ++ ",{value:" ++ v ++ ",enumerable:true,writable:true,configurable:true});"

def observed (middle log expected : String) :=
  "var x=[];class C {y=(x.push('p'),'first');" ++ middle ++
  "'y'=(x.push('r'),'last');}var c=new C();" ++ check "'y'" expected ++
  "assert.compareArray(x,[" ++ log ++ "]);"

def repeatedKey (log value : String) :=
  observed "['y']=(x.push('q'),'last');" log value

def sym (closure : String) :=
  "var x=[];var y=Symbol();var C=class{[y]=(x.push('1'),'a');[y]=(x.push('2'),'b');}" ++
  closure ++ "var c=new C();" ++ check "y" "'b'" ++ "assert.compareArray(x,['1','2']);"

def objects (exotic second third : String) :=
  "var err=function(){throw new Test262Error();};" ++
  "var obj1={[Symbol.toPrimitive]:" ++ exotic ++ ",toString:err,valueOf:err};" ++
  "var obj2={toString:" ++ second ++ ",valueOf:err};" ++
  "var obj3={toString:undefined,valueOf:" ++ third ++ "};"

def fn (value : String) := "function(){return " ++ value ++ ";}"

def objectCase (x y z : String) :=
  objects x y z ++ "class C{[obj1]=4;[obj2]=0;[obj3]=7;}var c=new C();" ++
    check "'m'" "4" ++ check "'n'" "0" ++ check "'o'" "7"

def symbolCase (wanted : String) :=
  "var s1=Symbol();var s2=Symbol();var s3=Symbol();" ++
    objects (fn "s1") (fn "s2") (fn "s3") ++
    "var C=class{[obj1]=1;[obj2]=2;[obj3]=3;}\nvar c=new C();" ++
    check wanted "1" ++ check "s2" "2" ++ check "s3" "3"

theorem repeated : logged (repeatedKey "'p','q','r'" "'last'") = true := by kernel_rfl
theorem missing_push : logged (repeatedKey "'p','r'" "'last'") = false := by kernel_rfl
theorem swapped : logged (repeatedKey "'p','r','q'" "'last'") = false := by kernel_rfl
theorem stale : logged (repeatedKey "'p','q','r'" "'first'") = false := by kernel_rfl
theorem wrong_helper : accepted (repeatedKey "'p','q','r'" "'last'") = false := by kernel_rfl
theorem repeat_symbol : logged (sym "\n") = true := by kernel_rfl
theorem no_asi : logged (sym " ") = false := by kernel_rfl
theorem all_paths : accepted (objectCase (fn "'m'") (fn "'n'") (fn "'o'")) = true := by kernel_rfl
theorem first_throw : accepted (objectCase "err" (fn "'n'") (fn "'o'")) = false := by kernel_rfl
theorem second_throw : accepted (objectCase (fn "'m'") "err" (fn "'o'")) = false := by kernel_rfl
theorem no_method : accepted (objectCase (fn "'m'") (fn "'n'") "undefined") = false := by kernel_rfl
theorem return_asi : accepted (objectCase (fn "\n'm'") (fn "'n'") (fn "'o'")) = false :=
  by kernel_rfl
theorem symbols : accepted (symbolCase "s1") = true := by kernel_rfl
theorem different_symbols : accepted (symbolCase "s2") = false := by kernel_rfl
theorem no_string : accepted (symbolCase "'s1'") = false := by kernel_rfl
theorem no_residue : accepted (symbolCase "s1" ++ "void 0;") = false := by kernel_rfl
theorem deleted : accepted (symbolCase "s1" ++ check "s1" "1") = false := by kernel_rfl
theorem no_extra : logged (symbolCase "s1") = false := by kernel_rfl
end JsProof.Test262.ClassFieldKeys
