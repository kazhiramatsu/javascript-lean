import Test262IntlCollatorFilter

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorFilter.Tests
open Values (Text)
open Objects.Intl.Options (ascii)
open Objects.Intl.CollatorFilter (choose)
open Objects.ArrayCallback

def sample (link : String) :=
  "var locales=['de','en','es','it'];locales=Intl.Collator.supportedLocalesOf(" ++
  "locales,{localeMatcher:'lookup'});locales.forEach(function(locale){" ++
  "var target='a';var input=['A','ã','á','a','a'];" ++
  "var expected={'base':['A','ã','á','a','a'],'accent':['A','a','a']," ++
  "'case':['ã','á','a','a'],'variant':['a','a']};" ++
  "Object.getOwnPropertyNames(expected).forEach(function(sensitivity){" ++
  "var collator=new Intl.Collator([locale],{usage:'search',sensitivity:sensitivity," ++
  "localeMatcher:'lookup'});var matches=input.filter(function(v){return" ++ link ++
  "collator.compare(v,target)===0;});assert.compareArray(matches,expected[sensitivity]);});});"

def run (link : String) : Bool :=
  match lexAll (sample link) with
  | .ok t => ((parse t).map verify).getD false
  | _ => false

example : run " " = true := by kernel_rfl
example : run "/*\n*/ " = false := by kernel_rfl
example : choose .accent [225] [227] = false := by kernel_rfl
example : choose .casing [225] [227] = true := by kernel_rfl
example : choose .casing [225] [193] = false := by kernel_rfl
example : verify ⟨[97],[[97],[97]],⟨[[97]],[[97]],[[97]],[[97]]⟩⟩ = false := by kernel_rfl
example : verify ⟨[97],[],⟨[],[],[],[]⟩⟩ = false := by kernel_rfl

def words : List Objects.Value := [.primitive (.text []),.primitive (.text [99]),.undef]
def heap : Objects.Heap Unit := ⟨[Dense.buffer none words],()⟩
example (call : Objects.Calls Unit) (fn : Nat) :
    ∃ t, DenseFilter.Filtered call heap t 0 fn id none words [.primitive (.text [99])] :=
  DenseFilter.execute (xs:=words) call fn id rfl (by decide)
example (call : Objects.Calls Unit) (fn : Nat) :
    ∃ t, DenseFilter.Filtered call heap t 0 fn (fun _ => indexValue 0) none words [] :=
  DenseFilter.execute (xs:=words) call fn _ rfl (by decide)
example (call : Objects.Calls Unit) (fn : Nat) :
    ∃ t, DenseFilter.Filtered call heap t 0 fn (fun _ => boolean true) none words words :=
  DenseFilter.execute (xs:=words) call fn _ rfl (by decide)

end JsProof.Test262.IntlCollatorFilter.Tests

#print axioms JsProof.Test262.IntlCollatorFilter.passBoth
#print axioms JsProof.Test262.IntlCollatorFilter.verified
