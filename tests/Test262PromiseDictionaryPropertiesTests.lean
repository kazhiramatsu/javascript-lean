import Test262Reflexivity
import Test262PromiseDictionaryProperties

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.PromiseDictionaryProperties.Checks
open Objects Values


open GeneratorMeta (ascii key)

def attr (x : Holder) (s : String) (v : PromiseDictionary.Check.Expected) : Request :=
  ⟨x,ascii s,v,true,true,true⟩
def root : PromiseDictionary.Check.Test := .same (.parent none) (.scalar .null)
def n (i : Nat) := PromiseDictionary.Check.Expected.scalar (.number (Number.ofNat i))
def data (r : List Request) : Program :=
  ⟨.all,⟨.empty,.literal,[.data (key "one") ⟨false,n 3⟩]⟩,[root],false,r⟩
def one := attr .result "one" (n 3)
example : verify (data [one]) = true := by kernel_rfl
example : verify (data [one,one]) = false := by kernel_rfl
example : verify (data [{one with writable:=false}]) = false := by kernel_rfl
example : verify (data [{one with configurable:=false}]) = false := by kernel_rfl
example : verify (data [{one with enumerable:=false}]) = false := by kernel_rfl
example : verify (data [{one with expected:=n 2}]) = false := by kernel_rfl
example : replacement (GeneratorMeta.num 3) = some (GeneratorMeta.num 2) := by kernel_rfl
example : replacement (GeneratorMeta.str "unlikelyValue") =
    some (GeneratorMeta.str "unlikelyValue2") := by kernel_rfl

def saved (capture : Bool) (first : String) (reason : PromiseDictionary.Check.Expected) : Program :=
  ⟨.settled,⟨.saved,.literal,[.data (key "rejected") ⟨true,.localName "error"⟩,
     .data (key "fulfilled") ⟨false,.scalar (.flag true)⟩]⟩,
    [root,.same (.parent (some (key "fulfilled"))) .prototype,
      .same (.parent (some (key "rejected"))) .prototype],capture,
    [attr .result "rejected" (.localName first),attr .result "fulfilled" (.localName "fulfilledEntry"),
     attr .rejected "reason" reason,attr .fulfilled "value" (.scalar (.flag true)),
     attr .fulfilled "status" (.scalar (.text (ascii "fulfilled"))),
     attr .rejected "status" (.scalar (.text (ascii "rejected"))) ]⟩
example : verify (saved true "rejectedEntry" (.localName "error")) = true := by kernel_rfl
example : verify (saved true "fulfilledEntry" (.localName "error")) = false := by kernel_rfl
example : verify (saved true "rejectedEntry" (.localName "rejectedEntry")) = false := by kernel_rfl
example : verify (saved false "rejectedEntry" (.localName "error")) = false := by kernel_rfl

def accepts (write : String) :=
  match lexAll ("asyncTest(function(){return Promise.allKeyed({a:Promise.resolve(0)})." ++
      "then(function(result){assert.sameValue(Object.getPrototypeOf(result),null);" ++
      "verifyProperty(result,'a',{value:0,writable:" ++ write ++
      ",enumerable:true,configurable:true});});});") with
  | .ok ts => (parse ts).any verify
  | _ => false
example : accepts "true" = true := by kernel_rfl
example : accepts "false" = false := by kernel_rfl
example : accepts "true, get: undefined" = false := by kernel_rfl

#print axioms JsProof.Test262.PromiseDictionaryProperties.passBoth
#print axioms JsProof.Test262.PromiseDictionaryProperties.Probed.gone
#print axioms JsProof.Test262.PromiseDictionaryProperties.tested
end JsProof.Test262.PromiseDictionaryProperties.Checks
