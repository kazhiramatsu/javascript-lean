import Test262Reflexivity
import Test262IntlSubclass

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlSubclass.Checks
open Objects Values
open Intl.Options (ascii)

open Intl.Subclass

example (r : Boxing.Realm Unit) :
    Lineage.objectGet r (state .segmenter false) (.object 9) =
      some (.normal (.object 6),state .segmenter false) := rfl

example (r : Boxing.Realm Unit) :
    Lineage.objectGet r (state .segmenter false) (.object 9) ≠
      some (.normal (.object 2),state .segmenter false) := by
  intro wrong
  cases wrong

example (k : Intl.Subclass.Kind) (call : Calls Unit) :
    Get call (finish false k.property) 9 putTag (.object 9) 1
      (.normal yes,finish false k.property) := (constructed k false).after call

example (k : Intl.Subclass.Kind) (api : FunctionDispatch.Invoke Unit)
    (r : Boxing.Realm Unit) (args : List Objects.Value) :
    Invocation.invoke (invoke api r) (state k false) (.object 9) (Intl.Options.field k.property) args =
      forward api k (state k false) (.object 9) args :=
  ((methods k false 9 (.inl rfl)).direct api r args).trans
    ((methods k false 9 (.inl rfl)).indirect api args).symm

def whole : Partition :=
  ⟨[hello],rfl,by
    intro x h
    cases h with
    | head => intro e;cases e
    | tail _ bad => cases bad⟩

example : Segmented 9 whole ∧ Segmented 8 whole := segmentComparison.agrees whole
example : verify false .segmenter = false := rfl

def lex (s : String) :=
  match lexAll s with
  | .ok ts => ts
  | _ => []

def helper (a b : String) := Read.helper (lex ("function segments(iterator){return" ++ a ++
  "[...iterator].map(result" ++ b ++ "=> result.segment);}"))
example : helper " " " " = some [] := by kernel_rfl
example : helper "/*\n*/" " " = none := by kernel_rfl
example : helper " " "\n" = none := by kernel_rfl

def classHead (args : String) := (PromiseMethod.take (Read.definition .locale)
  (lex ("class CustomLocale extends Intl.Locale{constructor(locales,options){super(" ++
    args ++ ");this.isCustom=true;}}"))).isSome
example : classHead "locales, options" = true := by kernel_rfl
example : classHead "options, locales" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlSubclass.passBoth
end JsProof.Test262.IntlSubclass.Checks
