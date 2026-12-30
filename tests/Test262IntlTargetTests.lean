import Test262Reflexivity
import Test262IntlTarget

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlTarget.Checks
open Objects Values


open GeneratorMeta (ascii)

def remote (expect : Bool) : Program :=
  let step := fun x => Item.mk x (.tag "en") (.intrinsic expect .locale)
  ⟨.other true,.locale,[step (.literal (.text [51])),step .symbol,
    step (.literal .nan),step (.literal (.number true 2)),step (.literal .undef),
    step (.literal .null)]⟩

example : verify true (remote true) = true := by kernel_rfl
example : verify false (remote true) = false := by kernel_rfl
example : verify true (remote false) = false := by kernel_rfl

def single (x : ProtoRealm.Input) (expected : Expect) : Program :=
  ⟨.single,.display,[⟨x,.language,expected⟩]⟩
example : verify true (single (.literal .undef) (.intrinsic true .display)) = true := by kernel_rfl
example : verify true (single (.literal .undef) .supplied) = false := by kernel_rfl
example : verify true (single .object (.intrinsic true .display)) = false := by kernel_rfl
example : verify true (single .object .supplied) = true := by kernel_rfl
example : verify false ⟨.custom,.segmenter,[⟨.object,.omitted,.supplied⟩]⟩ =
    true := by kernel_rfl
example : verify false ⟨.custom,.segmenter,[⟨.object,.omitted,.intrinsic false .segmenter⟩]⟩ =
    false := by kernel_rfl
example : verify true ⟨.single,.locale,[⟨.symbol,.omitted,.intrinsic true .locale⟩]⟩ =
    false := by kernel_rfl

def accepts (argument observed : String) :=
  match lexAll ("var other=$262.createRealm().global;var C=new other.Function(" ++ argument ++
      ");C.prototype=NaN;var o=Reflect.construct(Intl.NumberFormat,[],C);" ++
      "assert.sameValue(Object.getPrototypeOf(o)," ++ observed ++ ".prototype);") with
  | .ok ts => (parse ts).any (verify true)
  | _ => false
example : accepts "" "other.Intl.NumberFormat" = true := by kernel_rfl
example : accepts "'return 0;'" "other.Intl.NumberFormat" = false := by kernel_rfl
example : accepts "" "Intl.NumberFormat" = false := by kernel_rfl
example : accepts "" "other.Intl.ListFormat" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlTarget.wrongRealm
#print axioms JsProof.Test262.IntlTarget.forwarded
#print axioms JsProof.Test262.IntlTarget.passBoth
end JsProof.Test262.IntlTarget.Checks
