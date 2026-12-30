import Test262Reflexivity
import Test262IntlOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlOrder.Checks
open Objects Values



open GeneratorMeta (ascii)
open Objects.Intl.Options.Order (check)

def supplies (k v : String) : Intl.Options.Order.Property :=
  ⟨k,.supply (ascii k) (ascii (k ++ "!")) (ascii v)⟩

example : check .list 5 ⟨[supplies "style" "long",supplies "type" "unit"],false,
  ["type","type!","style","style!"].map ascii⟩ = true := by kernel_rfl
example : check .list 5 ⟨[supplies "style" "long",supplies "type" "unit"],false,
  ["style","style!","type","type!"].map ascii⟩ = false := by kernel_rfl
example : check .relative 3 ⟨[⟨"style",.custom⟩,⟨"numeric",.poison []⟩,
  ⟨"numberingSystem",.record [80]⟩],true,[[80]]⟩ = true := by kernel_rfl
example : check .relative 3 ⟨[⟨"style",.poison []⟩,⟨"numeric",.custom⟩],true,[]⟩ = false := by kernel_rfl
example : check .segmenter 5 ⟨[supplies "lineBreakStyle" "x"],false,[]⟩ = true := by kernel_rfl
example : check .segmenter 5 ⟨[supplies "granularity" "x"],false,
  ["granularity","granularity!"].map ascii⟩ = false := by kernel_rfl

def sample (gap : String) :=
  "const callOrder=[];new Intl.ListFormat([],{get type(){callOrder.push('r');return" ++
  gap ++ "{toString(){callOrder.push('c');return 'unit';}};}});" ++
  "assert.compareArray(callOrder,['r','c']);"

def accept (gap : String) :=
  match lexAll (sample gap) with
  | .ok ts => (parse ts).any verify
  | _ => false
example : accept "/**/" = true := by kernel_rfl
example : accept "/*\n*/" = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.Options.Order.Trace.aborted
#print axioms JsProof.Test262.IntlOrder.passBoth
end JsProof.Test262.IntlOrder.Checks
