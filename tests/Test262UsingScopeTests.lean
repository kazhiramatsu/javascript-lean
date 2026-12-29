import Test262Reflexivity
import Test262UsingScope

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.UsingScope.Checks
open Objects Values





def accepted (h : Bool) (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify h)
  | _ => false

def wrap (s : String) := "asyncTest(async function(){ " ++ s ++ " });"

example : accepted true (wrap "using x=undefined;") = true := by kernel_rfl
example : accepted true (wrap "await using x=null;") = true := by kernel_rfl
example : accepted false "{using x=undefined;}" = true := by kernel_rfl
example : accepted false (wrap "await using x=null;") = false := by kernel_rfl
example : accepted true (wrap "await /*\n*/using x=null;") = false := by kernel_rfl
example : accepted true (wrap "await using /*\n*/x=null;") = false := by kernel_rfl
example : accepted false "using x=null;" = false := by kernel_rfl
example : accepted false "{using x=null;throw x;}" = false := by kernel_rfl

def asyncCall (ctor body : String) := wrap
  ("await assert.throwsAsync(" ++ ctor ++ ",async function(){" ++ body ++ "});")

example : accepted true (asyncCall "ReferenceError" "await using x=x+1;") = true := by kernel_rfl
example : accepted true (asyncCall "ReferenceError" "x;await using x=null;") = true := by kernel_rfl
example : accepted true (asyncCall "TypeError" "x;await using x=null;") = false := by kernel_rfl
example : accepted true (asyncCall "ReferenceError" "await using x=null;x;") = false := by kernel_rfl

def earlier (br : String) :=
  "function f(){return" ++ br ++ "x+1;}assert.throws(ReferenceError,function(){f();});"

example : accepted true (wrap (earlier " " ++ "await using x=null;")) = true := by kernel_rfl
example : accepted true (wrap (earlier "\n" ++ "await using x=null;")) = false := by kernel_rfl
example : accepted false ("{" ++ earlier " " ++ "using x=null;}") = true := by kernel_rfl
example : accepted false "assert.throws(ReferenceError,function(){(function(){using x=x+1;}());});"
  = true := by kernel_rfl
example : order ⟨.procedure,true,true,.self⟩ =
    [.forward 3 4,.adopt 5 1,.checkType 21 5,.forward 1 6,.complete 0,.observe] := rfl
example : order ⟨.procedure,true,true,.captured⟩ = [.complete 0,.observe] := rfl
example : order ⟨.procedure,true,false,.simple true⟩ = [.observe] := rfl
-- A lexical declaration completes with Empty, which propagates the
-- earlier directive. A helper call produces an explicit undefined.
example (x : Bool) : Program.scriptValue ⟨.block,false,false,.simple x⟩ true =
    GeneratorMeta.str "use strict" := rfl
example (x : Bool) : Program.scriptValue ⟨.block,false,false,.simple x⟩ false = .undef := rfl
example (x : Bool) : Program.scriptValue ⟨.procedure,true,true,.simple x⟩ true = .undef := rfl
example : Program.scriptValue ⟨.block,false,false,.captured⟩ true = .undef := rfl
example : Program.scriptValue ⟨.block,false,false,.earlier⟩ true = .undef := rfl

#print axioms JsProof.Test262.UsingScope.Program.propagation
#print axioms JsProof.Test262.UsingScope.passBoth
end JsProof.Test262.UsingScope.Checks
