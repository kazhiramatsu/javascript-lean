import Test262RegExpQuote
import Test262Reflexivity

/-! Two spelling policies for the same input. Their parsed patterns
are syntactically different. Both match the empty string at each
candidate position with exactly the same cursor and captures. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpQuote.Choices
open Objects
open RegExpQuotation (Admitted Implementation Same)

def input : RegExpDisplay.Original := ⟨[],[]⟩
def epsilon : RegExpCore.Code := ⟨.empty,0,false,false,false⟩
def either : RegExpCore.Code := ⟨.alt .empty .empty,0,false,false,false⟩

def alternative : Implementation RegExpCore.Code :=
  {reference with render := fun _ => [124]}

theorem original : Admitted Same reference input epsilon epsilon :=
  example_exists (by kernel_rfl)

theorem alternate : Admitted Same alternative input epsilon either :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,⟨rfl,rfl,rfl,rfl,fun _ _ => rfl⟩⟩

theorem different :
    reference.program input ≠ alternative.program input ∧ epsilon.pattern ≠ either.pattern :=
  ⟨(by intro same;cases same),(by intro same;cases same)⟩

theorem denied_eval (h : StringScripts.World) :
    evaluate family alternative (fun _ => false) input h = none :=
  denied _ _ rfl _

theorem delimiter_injection :
    reference.parse [47,124,47,59,120] = none := by kernel_rfl

end JsProof.Test262.RegExpQuote.Choices

#print axioms JsProof.Test262.RegExpQuote.Choices.original
#print axioms JsProof.Test262.RegExpQuote.Choices.alternate
#print axioms JsProof.Test262.RegExpQuote.Choices.different
#print axioms JsProof.Test262.RegExpQuote.Choices.denied_eval
#print axioms JsProof.Test262.RegExpQuote.Choices.delimiter_injection

