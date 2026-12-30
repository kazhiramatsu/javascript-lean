import Test262IntlCollatorRequested

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.IntlCollatorRequested.Tests
open Objects.Intl.Options (ascii)
open Objects.Intl.CollatorRequested
open Objects.Intl.CollatorKeys (sample)

def probe (relation expected : String) : String :=
  "var extensions=['-u-co-phonebk-kn','-u-kn-co-phonebk','-u-co-phonebk-kn-true'," ++
  "'-u-kn-true-co-phonebk',];extensions.forEach(function(extension){" ++
  "var defaultLocale=new Intl.Collator().resolvedOptions().locale;" ++
  "var collator=new Intl.Collator([defaultLocale+extension],{usage:'sort'});" ++
  "var locale=collator.resolvedOptions().locale;var numeric=collator.resolvedOptions().numeric;" ++
  "if(numeric!==undefined){assert.sameValue(numeric," ++ expected ++ ",'x'+numeric+'y');" ++
  "assert.sameValue(locale.indexOf('-kn-false'),-1,'a');" ++
  "assert.sameValue(locale.indexOf('-kn-true'),-1,'b');" ++
  "assert.sameValue(locale.indexOf('-kn')" ++ relation ++ "0,true,'c');}});"

def run (s : String) := match lexAll s with
  | .ok ts => ((parse ts).map (verify false)).getD false
  | _ => false

example : run (probe ">=" "true") = true := by kernel_rfl
example : run (probe "> =" "true") = false := by kernel_rfl
example : run (probe ">=" "false") = false := by kernel_rfl
example : verify false (.omitted [] true true) = false := rfl
example : verify true (.matrix [.casing,.numeric]) = false := rfl
example : verify true (.matrix [.numeric,.casing]) = true := rfl
example : other .casing (.string (ascii "lower")) = some (.string (ascii "false")) := rfl
example : other .casing (.string (ascii "false")) = some (.string (ascii "lower")) := rfl
example : other .numeric (.flag false) = some (.flag true) := rfl
example : (result .german ⟨false,false⟩ sample).locale = ascii "de-u-co-phonebk-kn" := rfl
example : (result .us ⟨true,true⟩ sample).locale = ascii "en-US-u-kn" := rfl
example : Complete sample .us .casing ⟨true,true⟩ := complete (possible _ _) rfl

def compared (suffix : String) : Bool :=
  match lexAll ("assert.sameValue(result,value,'setting '+option.property+' with '+"
      ++ suffix ++ ");") with
  | .ok ts => match IntlCollatorRequested.compare ts with
      | some [] => true
      | _ => false
  | _ => false

example : compared "option.key+'!'" = true := by kernel_rfl
example : compared "other.key+'!'" = false := by kernel_rfl
example : compared "option.key" = false := by kernel_rfl
example : compared "option.key+mutate()" = false := by kernel_rfl

def checkedDiscovery : Bool :=
  let update := "opt={};opt[option.property]=value;"
  let read := "result=collator.resolvedOptions()[option.property];"
  let cond := "result!==undefined&&supportedValues.indexOf(result)===-1"
  match lexAll ("option.values.forEach(function(value){" ++ update ++
      "collator=new Intl.Collator([defaultLocale],opt);" ++ read ++ "if(" ++ cond ++
      "){supportedValues.push(result);}});") with
  | .ok ts => match PromiseMethod.take discover ts with
      | some [] => true
      | _ => false
  | _ => false

example : checkedDiscovery = true := by kernel_rfl

end JsProof.Test262.IntlCollatorRequested.Tests

#print axioms JsProof.Test262.IntlCollatorRequested.passBoth
#print axioms JsProof.Test262.IntlCollatorRequested.verified
