import Test262Reflexivity
import Test262PromiseDictionaryRecords

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.PromiseDictionaryRecords.Checks
open Objects Values


open GeneratorMeta (ascii key)

def done : Promise := ⟨false,.scalar .null⟩
def n (i : Nat) := PromiseDictionary.Check.Expected.scalar (.number (Number.ofNat i))
def proto : PromiseDictionary.Check.Test := .same (.parent none) (.scalar .null)
def ok (p : Program) := verify p.compare p

def accessor (e : Bool) : Program :=
  ⟨.settled,⟨.empty,.literal,[.poison (key "unused") e,.data (key "item") done]⟩,
     [proto,.order true [ascii "item"],.same (.property (key "item") (some (key "value"))) (.scalar .null)]⟩
example : ok (accessor false) = true := by kernel_rfl
example : ok (accessor true) = false := by kernel_rfl
example : verify false (accessor false) = false := by kernel_rfl

def hidden (config : Bool) : Program :=
  ⟨.all,⟨.empty,.proxy,[.define (key "used") done true config]⟩,[proto,.same (.length false) (n 0)]⟩
example : ok (hidden true) = true := by kernel_rfl
example : ok (hidden false) = false := by kernel_rfl

example : ok ⟨.all,⟨.empty,.function,[.assign (key "k") done]⟩,
    [proto,.save,.same (.length true) (n 1),.same (.own (key "name")) (.scalar (.flag false)),
      .same (.own (key "length")) (.scalar (.flag false))]⟩ = true := by kernel_rfl
example : ok ⟨.all,⟨.empty,.inherited done,[.assign (key "local") done]⟩,
    [proto,.order true [ascii "local"],.same (.own (key "inherited")) (.scalar (.flag false))]⟩ =
      true := by kernel_rfl

def symbols (sym : String) : Program :=
  ⟨.all,⟨.symbols,.bare,[.assign (.symbol 0) done,.define (.symbol 1) done false false,
     .data (key "last") done]⟩,[proto,.save,.same (.length true) (n 2),
     .same (.keyAt 1) (.localName sym),.same (.property (.symbol 0) none) (.scalar .null),
     .same (.own (.symbol 1)) (.scalar (.flag false))]⟩
example : ok (symbols "sym") = true := by kernel_rfl
example : ok (symbols "hiddenSym") = false := by kernel_rfl

def many (x : String) : Program :=
  ⟨.settled,⟨.pair,.literal,[.data (key "a") done,.data (key "b") ⟨true,.localName "obj1"⟩,
     .data (key "c") done,.data (key "d") done,.data (key "e") done,
     .data (key "f") ⟨false,.localName "obj2"⟩]⟩,
      [proto,.order true (["a","b","c","d","e","f"].map ascii),
       .same (.property (key "f") (some (key "value"))) (.localName "obj2"),
       .same (.property (key "b") (some (key "reason"))) (.localName x)]⟩
example : ok (many "obj1") = true := by kernel_rfl
example : ok (many "obj2") = false := by kernel_rfl

def declared (v : String) :=
  match lexAll ("var input = {}; Object.defineProperty(input,'k',{value:Promise.resolve(null)," ++
    "enumerable:true, configurable:false}); asyncTest(function(){return Promise.allKeyed(" ++ v ++ ")") with
  | .ok ts => (Read.declared ts).isSome
  | _ => false

example : declared "input" = true := by kernel_rfl
example : declared "proto" = false := by kernel_rfl

#print axioms JsProof.Test262.PromiseDictionaryRecords.passBoth
#print axioms JsProof.Test262.PromiseDictionaryRecords.ordinary_omission
#print axioms JsProof.Test262.PromiseDictionaryRecords.ignore
#print axioms JsProof.Test262.PromiseDictionaryRecords.ignore_inside
#print axioms JsProof.Test262.PromiseDictionaryRecords.omission
end JsProof.Test262.PromiseDictionaryRecords.Checks
