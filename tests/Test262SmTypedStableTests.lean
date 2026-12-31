import Test262SmTypedStable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedStable.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example (e : Objects.Compound.Power.Engine)
    (accurate : ∀ i, 2 ≤ i → i ≤ 10 → Objects.Compound.Power.ExactAt e 2 i) (le : Bool) :
    Loop e le 10 2 27 :=
  conditional_success (sufficient (by decide : 2 ≤ 2) (by decide : 10 ≤ 10) accurate)

example (le : Bool) : Rejected displaced 2 le := counterexample (by decide) le

example : inspect "for(let i=4;i<=6;++i){let length=2**i;let ta=new Int8Array(length);ta[0]=2;ta[1]=1;ta[2]=0;for(let i=3;i<length;++i){ta[i]=4;}ta.sort((a,b)=>(a/4|0)-(b/4|0));assert.sameValue(ta[0],2);assert.sameValue(ta[1],1);assert.sameValue(ta[2],0);}" = some true := by kernel_rfl
example : inspect "for(let i=1;i<=6;++i){let length=2**i;let ta=new Int8Array(length);ta[0]=2;ta[1]=1;ta[2]=0;for(let i=3;i<length;++i){ta[i]=4;}ta.sort((a,b)=>(a/4|0)-(b/4|0));assert.sameValue(ta[0],2);assert.sameValue(ta[1],1);assert.sameValue(ta[2],0);}" = some false := by kernel_rfl
example : inspect "for(let i=4;i<=6;++i){let length=2**i;let ta=new Int8Array(length);ta[0]=2;ta[1]=1;ta[2]=0;for(let i=3;i<length;++i){ta[i]=4;}ta.sort((a,b)=>(a/4|0)-(b/4|0));assert.sameValue(ta[0],0);assert.sameValue(ta[1],1);assert.sameValue(ta[2],0);}" = some false := by kernel_rfl
example : inspect "for(let i=4;i<=6;++i){let length=2**i;let ta=new Int8Array(length);ta[0]=2;ta[1]=1;ta[2]=0;for(let i=3;i<length;++i){ta[i]=4;}ta.sort((a,b)\n=>(a/4|0)-(b/4|0));assert.sameValue(ta[0],2);assert.sameValue(ta[1],1);assert.sameValue(ta[2],0);}" = none := by kernel_rfl
example : inspect "for(let i=4;i<=6;++i){let length=2**i;let ta=new Int8Array(length);ta[0]=2;ta[1]=1;ta[2]=0;for(let i=3;i<length;++i){ta[i]=4;}ta.sort((a,b)=>(a/2|0)-(b/4|0));assert.sameValue(ta[0],2);assert.sameValue(ta[1],1);assert.sameValue(ta[2],0);}" = none := by kernel_rfl
example : inspect "for(let i=4;i<=6;++i){let length=2**i;let ta=new Int8Array(length);ta[0]=2;ta[1]=1;ta[2]=0;for(let i=3;i<length;++i){ta[2]=4;}ta.sort((a,b)=>(a/4|0)-(b/4|0));assert.sameValue(ta[0],2);assert.sameValue(ta[1],1);assert.sameValue(ta[2],0);}" = none := by kernel_rfl
example : inspect "for(let i=4;i<=6;++i){let length=2**i;let ta=new Int8Array(length);ta[0]=2;ta[1]=1;ta[2]=0;for(let i=3;i<length;++i){ta[i]=4;}ta.sort((a,b)=>(a/4|0)-(b/4|0));assert.sameValue(ta[0],2);assert.sameValue(ta[1],1);assert.sameValue(ta[2],0);};" = none := by kernel_rfl

end JsProof.Test262.SmTypedStable.Tests

#print axioms JsProof.Test262.SmTypedSeries.atLog
#print axioms JsProof.Test262.SmTypedSeries.Applied
#print axioms JsProof.Test262.SmTypedSeries.valid
#print axioms JsProof.Test262.SmTypedSeries.applied
#print axioms JsProof.Test262.SmTypedSeries.Data
#print axioms JsProof.Test262.SmTypedSeries.data
#print axioms JsProof.Test262.SmTypedSeries.Data.fetch
#print axioms JsProof.Test262.SmTypedSeries.view
#print axioms JsProof.Test262.SmTypedSeries.cell
#print axioms JsProof.Test262.SmTypedSeries.Callback
#print axioms JsProof.Test262.SmTypedSeries.Positioned
#print axioms JsProof.Test262.SmTypedSeries.position
#print axioms JsProof.Test262.SmTypedSeries.Sorts
#print axioms JsProof.Test262.SmTypedSeries.sorted
#print axioms JsProof.Test262.SmTypedSeries.Sorts.observed
#print axioms JsProof.Test262.SmTypedStable.input
#print axioms JsProof.Test262.SmTypedStable.size
#print axioms JsProof.Test262.SmTypedStable.small
#print axioms JsProof.Test262.SmTypedStable.constant
#print axioms JsProof.Test262.SmTypedStable.fixed
#print axioms JsProof.Test262.SmTypedStable.stable
#print axioms JsProof.Test262.SmTypedStable.Compared
#print axioms JsProof.Test262.SmTypedStable.Result
#print axioms JsProof.Test262.SmTypedStable.run
#print axioms JsProof.Test262.SmTypedStable.Length
#print axioms JsProof.Test262.SmTypedStable.Window
#print axioms JsProof.Test262.SmTypedStable.exact_inputs
#print axioms JsProof.Test262.SmTypedStable.aligned
#print axioms JsProof.Test262.SmTypedStable.sufficient
#print axioms JsProof.Test262.SmTypedStable.powers
#print axioms JsProof.Test262.SmTypedStable.realized
#print axioms JsProof.Test262.SmTypedStable.Loop
#print axioms JsProof.Test262.SmTypedStable.conditional_success
#print axioms JsProof.Test262.SmTypedStable.count
#print axioms JsProof.Test262.SmTypedStable.displaced
#print axioms JsProof.Test262.SmTypedStable.empty
#print axioms JsProof.Test262.SmTypedStable.Ignored
#print axioms JsProof.Test262.SmTypedStable.ignored
#print axioms JsProof.Test262.SmTypedStable.Rejected
#print axioms JsProof.Test262.SmTypedStable.counterexample
#print axioms JsProof.Test262.SmTypedStable.distinct
#print axioms JsProof.Test262.SmTypedStable.piece
#print axioms JsProof.Test262.SmTypedStable.scheme
#print axioms JsProof.Test262.SmTypedStable.lex
#print axioms JsProof.Test262.SmTypedStable.Program
#print axioms JsProof.Test262.SmTypedStable.assertion
#print axioms JsProof.Test262.SmTypedStable.parse
#print axioms JsProof.Test262.SmTypedStable.Domain
#print axioms JsProof.Test262.SmTypedStable.approved
#print axioms JsProof.Test262.SmTypedStable.Runs
#print axioms JsProof.Test262.SmTypedStable.approved_iff
#print axioms JsProof.Test262.SmTypedStable.Pass
#print axioms JsProof.Test262.SmTypedStable.verified
#print axioms JsProof.Test262.SmTypedStable.Pass.replay
