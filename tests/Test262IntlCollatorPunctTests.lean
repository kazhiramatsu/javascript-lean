import Test262IntlCollatorPunct

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlCollatorPunct.Tests
open Objects.Intl.CollatorPunct

def accept (profile : Mode) (text : String) : Option Bool := do
  let .ok ts := lexAll text | none
  return verify profile (← parse ts)

def source (newline : String) :=
  "['en','th','ja'].forEach((locale)" ++ newline ++ "=>{" ++
  "[true,false].forEach((ignorePunctuation)=>{" ++
  "assert.sameValue((new Intl.Collator(locale,{ignorePunctuation}))." ++
  "resolvedOptions().ignorePunctuation,ignorePunctuation);});});"

def base (code title value : String) :=
  "assert.sameValue((new Intl.Collator('" ++ code ++ "')).resolvedOptions()." ++
  "ignorePunctuation," ++ value ++ ",'" ++ title ++ " default ignorePunctuation to " ++ value ++ "');"

def defaults (b : String) :=
  base "en" "English" "false" ++ base "th" "Thai" b ++ base "ja" "Japanese" "false"

example : accept .explicit (source " ") = some true := by kernel_rfl
example : accept .explicit (source "/*\n*/") = none := by kernel_rfl
example : accept .defaults (defaults "true") = some true := by kernel_rfl
example : accept .defaults (defaults "false") = some false := by kernel_rfl
def nested (truth : Bool) : Tokens :=
  let nums : Words := [.lb,.word "undefined",.comma,.word "true",.comma,.word "false",.rb]
  let openLoop (x : String) : Words := [.dot,.word "forEach",.lp,.lp,.word x,.rp,.arrow,.lc]
  let close : Words := [.rc,.rp,.semi]
  let left : Words := [.lb,.str [101,110],.comma,.str [116,104],.comma,.str [106,97],.rb]
  ((left ++ openLoop "locale" ++ nums ++ openLoop name ++ body truth ++ close ++ close).map
    fun k => ⟨k,false⟩)

example : parse (nested true) = some .compare := by kernel_rfl
example : parse (nested false) = none := by kernel_rfl
example : verify .compare .explicit = false := by kernel_rfl
example : verify .compare .compare = true := by kernel_rfl
example : ¬ Scale (Values.Number.ofInt (-2)) := outside.2
example : ¬ Scale (Values.Number.ofNat 0).negate := by
  intro neg
  exact (by decide : (Values.Number.ofNat 0).negate ≠ Values.Number.ofNat 0) (neg.tied rfl rfl)
example (b d l) : selected d l (some b) = b := rfl
example {xs} : ¬ ObservedDefaults (fun _ => false) xs := by
  intro observed
  cases necessary observed .thai

end JsProof.Test262.IntlCollatorPunct.Tests

#print axioms JsProof.Test262.IntlCollatorPunct.passBoth
#print axioms JsProof.Test262.IntlCollatorPunct.verified
