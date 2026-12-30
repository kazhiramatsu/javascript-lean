import Test262IntlCollatorKeys

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorKeys.Tests
open Objects.Intl.CollatorKeys
open Objects.Intl.Options (ascii)

def run (kind : Profile) (src : String) : Option Bool := do
  let .ok ts := lexAll src | none
  return verify kind (← parse ts)

def exampleCase (key : String) := "var tests=[{locale:'en-u-kn',numeric:true," ++
  "resolved:{locale:'en-u-kn',numeric:true}}];" ++
  "for(var {locale,numeric,resolved} of tests){" ++
  "var coll=new Intl.Collator(locale,{numeric});var resolvedOptions=coll.resolvedOptions();" ++
  "if(!resolvedOptions.hasOwnProperty('" ++ key ++ "')){continue;}" ++
  "assert.sameValue(resolvedOptions.locale,resolved.locale," ++
  "`Resolved locale for locale=${locale} with numeric=${numeric}`);" ++
  "assert.sameValue(resolvedOptions.numeric,resolved.numeric," ++
  "`Resolved numeric for locale=${locale} with numeric=${numeric}`);}"

example : run .optional (exampleCase "numeric") = some true := by kernel_rfl
example : run .co (exampleCase "numeric") = some false := by kernel_rfl
example : run .optional (exampleCase "collation") = none := by kernel_rfl
example : run .optional (exampleCase "numeric" ++ ";") = none := by kernel_rfl
example : run .tags ("var c=new Intl.Collator('en-x-u-co-phonebk');" ++
    "var resolved=c.resolvedOptions();assert.sameValue(resolved.collation,'default');") =
    some true := by kernel_rfl
example : run .tags ("var c=new Intl.Collator('en-u-co-phonebk');" ++
    "var resolved=c.resolvedOptions();assert.sameValue(resolved.collation,'default');") =
    some false := by kernel_rfl

def de (name : String) : Trial :=
  ⟨.co,ascii "de",ascii "phonebk",.string (ascii name)⟩

example : (de "pinyin").result.locale = ascii "de-u-co-phonebk" := by kernel_rfl
example : (de "pinyin").result.value = .string (ascii "phonebk") := by kernel_rfl
example : accepts .co ⟨de "pinyin",⟨ascii "de",.string (ascii "default")⟩⟩ =
    false := by kernel_rfl
example : (de "eor").result.locale = ascii "de" := by kernel_rfl
example : (de "phonebk").result.locale = ascii "de-u-co-phonebk" := by kernel_rfl
example : (Trial.mk .kf (ascii "en") (ascii "false")
    (.string (ascii "lower"))).result = ⟨ascii "en",.string (ascii "lower")⟩ := by kernel_rfl
example : inspected ⟨.kn,ascii "en",ascii "false",.flag true⟩ sample ⟨true,false⟩ =
    none := by kernel_rfl

def usage (expected : List Values.Text) : Program :=
  .probes [⟨.phone,none,expected,ascii "sort"⟩]
example : verify .usage (usage [ascii "phonebk",ascii "default"]) = true := by kernel_rfl
example : verify .usage (usage [ascii "phonebk"]) = false := by kernel_rfl
example : verify .usage (.probes [⟨.search,some .search,[ascii "default"],ascii "sort"⟩]) =
    false := by kernel_rfl
example : verify .usage (.probes [⟨.search,some .sort,[ascii "default"],ascii "sort"⟩]) =
    true := by kernel_rfl

end JsProof.Test262.IntlCollatorKeys.Tests

#print axioms JsProof.Test262.IntlCollatorKeys.passBoth
#print axioms JsProof.Test262.IntlCollatorKeys.verified
