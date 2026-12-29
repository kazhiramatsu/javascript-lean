import Test262Reflexivity
import Test262UsingName

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.UsingName.Checks
open Objects Values



open GeneratorMeta (ascii)

example : verify true ⟨true,.arrow,[],ascii "arrow"⟩ = true := by kernel_rfl
example : verify false ⟨false,.regular,[ascii "xFn"],ascii "fn"⟩ = true := by kernel_rfl
example : verify true ⟨true,.generator,[ascii "xGen"],ascii "gen"⟩ = true := by kernel_rfl
example : verify false ⟨false,.cover,[ascii "xCover"],ascii "cover"⟩ = true := by kernel_rfl
example : verify true ⟨true,.classes,[ascii "xCls",ascii "xCls2"],ascii "cls"⟩ =
    true := by kernel_rfl
example : verify false ⟨false,.classes,[ascii "x",ascii "xCls2"],ascii "cls"⟩ =
    false := by kernel_rfl
example : verify true ⟨true,.cover,[[]],ascii "cover"⟩ = false := by kernel_rfl
example : verify false ⟨false,.regular,[ascii "xFn"],ascii "x"⟩ = false := by kernel_rfl

def boundary (s : String) : Bool :=
  match lexAll ("Function.prototype[Symbol.dispose]=function(){}" ++ s ++ "{") with
  | .ok ts => (Read.extension ts).isSome
  | _ => false

example : boundary ";" = true := by kernel_rfl
example : boundary "/*\n*/" = true := by kernel_rfl
example : boundary "/* */" = false := by kernel_rfl

def arrowSyntax (s : String) : Bool :=
  match lexAll ("using arrow=()" ++ s ++ "=>{};") with
  | .ok ts => (Read.arrow false ts).isSome
  | _ => false

example : arrowSyntax " " = true := by kernel_rfl
example : arrowSyntax "\n" = false := by kernel_rfl

#print axioms JsProof.Test262.UsingName.passBoth
#print axioms JsProof.Test262.UsingName.nameSlot
end JsProof.Test262.UsingName.Checks
