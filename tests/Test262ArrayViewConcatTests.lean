import Test262Reflexivity
import Test262ArrayViewConcat

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArrayViewConcat.Checks
open Objects Values

def fragment (s : String) (r : Tokens → Option Tokens) :=
  match lexAll s with
  | .ok ts => (r ts).any List.isEmpty
  | _ => false

def stores := "ta_by_len[i]=items[i]=modulo===false?i:elems%modulo;}var ta=new type(items);"

example : fragment stores Read.stores = true := by kernel_rfl
example : fragment "ta_by_len[i]=items[i]=modulo===false?i:i%modulo;}var ta=new type(items);"
    Read.stores = false := by kernel_rfl
example : fragment ";if(typeof Float16Array!=='undefined'){max.push(false);TAs.push(Float16Array);}TAs"
    Read.feature = true := by kernel_rfl
example : fragment "assert.compareArray([].concat(v,v),[v,v]);v[Symbol.isConcatSpreadable]=true;assert.compareArray([].concat(v),items);"
    (Read.pair "v") = true := by kernel_rfl

example : fragment "ta=new type(1);var defValue=ta[0];var expected=new Array(3);expected[0]=defValue; Object.defineProperty(ta,'length',{value:4});ta[Symbol.isConcatSpreadable]=true;assert.compareArray([].concat(ta),expected);}"
    (fun ts => (Read.special ts).map Prod.snd) = true := by kernel_rfl
example : fragment "function concatTypedArray(type,elems,modulo){var items=new Array(elems);var ta_by_len=new type(elems);for(var i=0;i<elems;++i){"
    Read.init = true := by kernel_rfl

def count : Program := ⟨9,77,77,[some 8,none],[.uint8,.float32],true⟩
example : verify count = true := by kernel_rfl
example : verify {count with expected := 76} = false := by kernel_rfl
example : verify {count with number := 2051} = false := by kernel_rfl
example : verify {count with number := 2051, feature := false} = true := by kernel_rfl
example : verify {count with moduli := [none]} = false := by kernel_rfl

-- A different implementation result can satisfy the same premise.
example : Host (fun _ _ => .ofNat 259) 4027 .uint8 (some 8) :=
  ⟨.ofNat 142, by kernel_rfl,142, by decide,rfl⟩

example : ¬ FitsWidth .negZero .uint8 := by
  rintro ⟨k,small,same⟩
  have exact := Number.natural_exact (Nat.le_of_lt (Nat.lt_of_lt_of_le small
      (show 256^(TypedArrayResize.format .uint8).width ≤ 2^53 by decide)))
  rw [← same] at exact
  change some (true,0) = some (false,_) at exact
  cases exact

#print axioms JsProof.Objects.DataViews.SmallFloat.natural
#print axioms JsProof.Objects.TypedArrays.Naturals.unsigned_iff
#print axioms JsProof.Objects.ArrayConcat.Indexed.expanded
#print axioms JsProof.Test262.ArrayViewConcat.passBoth
end JsProof.Test262.ArrayViewConcat.Checks
