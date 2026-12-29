import Test262Reflexivity
import Test262ArrayLocaleElements
import Test262ArrayLocaleElementsArgs
import Test262ArrayLocaleElementsStrict

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArrayLocaleElements.Checks
open Objects Values




def reads (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | .error _ => false

def countExample (sep : String) :=
  "var n=0;var obj={toLocaleString:function(){n" ++ sep ++ "++}};"
    ++ "var arr=[obj,null,undefined,obj];arr.toLocaleString();"
    ++ "if(n!==2){throw new Test262Error('observed '+(n));}"

example : reads (countExample " ") = true := by kernel_rfl
example : reads (countExample "/*\n*/") = false := by kernel_rfl
example : verify ⟨.literal [.nil,.missing,.object],0⟩ = false := by kernel_rfl
example : verify ⟨.inherited,2⟩ = true := by kernel_rfl
example : verify ⟨.inherited,1⟩ = false := by kernel_rfl

def strictCheck (s : String) :=
  match lexAll s with
  | .ok ts => (Strict.parse ts).isSome
  | .error _ => false

def strictExample (space : String) :=
  "var listSeparator=['',''].toLocaleString();"
    ++ "Boolean.prototype.toString=function(){return" ++ space ++ "typeof this;};"
    ++ "assert.sameValue([true,false].toLocaleString(),('boolean'+listSeparator+'boolean'));"
example : strictCheck (strictExample " ") = true := by kernel_rfl
example : strictCheck (strictExample "\n") = false := by kernel_rfl
example : Args.verify ⟨[⟨[],[.unique,.unique,.missing]⟩]⟩ = true := by kernel_rfl
example : Args.parameters true [.object 2] = [.object 2,.undef] := by kernel_rfl
example : Args.parameters false [.object 2] = [] := by kernel_rfl
example : (lexAll "`msg ${label}`").toOption.isSome = true := by kernel_rfl
example : (lexAll "`msg ${call()}`").toOption.isSome = false := by kernel_rfl

def rowCall (isNull : Bool) : String :=
  "for(const {label,args" ++ (if isNull then ",expectedArgs" else "")
  ++ "} of testCases){assert.sameValue([" ++ (if isNull then "null" else "undefined")
  ++ "].toLocaleString(...args),'',`case ${label}`);}"

def tiny (spyResult : String) :=
  "const unique={toString(){return 'x';}};const testCases=[{label:'z',args:[unique]},];"
    ++ rowCall false ++ rowCall true ++ "if(typeof Intl!=='object'){"
    ++ "for(const {label,args} of testCases){const spy={toLocaleString(...receivedArgs){"
    ++ "assert.compareArray(receivedArgs,[],`trial ${label}`);return 'ok';}};"
    ++ "assert.sameValue([spy].toLocaleString(...args),'" ++ spyResult ++ "');}}"

def probe (value : String) :=
  match lexAll (tiny value) with
  | .ok ts => (Args.parse ts).any Args.verify
  | .error _ => false

example : probe "ok" = true := by kernel_rfl
example : probe "bad" = false := by kernel_rfl

#print axioms JsProof.Objects.ArrayLocale.pieces_iff
#print axioms JsProof.Objects.Iteration.Indexed.Literal.dense
#print axioms JsProof.Test262.ArrayLocaleElements.passBoth
#print axioms JsProof.Test262.ArrayLocaleElements.tooLong
#print axioms JsProof.Test262.ArrayLocaleElements.Strict.pass
#print axioms JsProof.Test262.ArrayLocaleElements.Strict.tooLong
#print axioms JsProof.Test262.ArrayLocaleElements.Args.onlyEmpty
#print axioms JsProof.Test262.ArrayLocaleElements.Args.passBoth
end JsProof.Test262.ArrayLocaleElements.Checks
