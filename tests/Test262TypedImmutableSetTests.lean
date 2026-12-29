import Test262TypedImmutableSet
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedImmutableSet.Unit
open Values Objects

def q : Row := ⟨.spy,.spy⟩
def data := [Datum.text [51],.text [53]]
def trial (strict : Bool) : Program :=
  ⟨strict,true,data,[q,⟨.number .ten,.first⟩],[[53],[98]],
    ⟨data,[note 7,note 7],[note 7]⟩⟩

example : verify (trial true) = true := by kernel_rfl
example : verify (trial false) = true := by kernel_rfl
example : verify {(trial true) with checks := ⟨data,[note 8,note 7],[note 7]⟩} = false := by kernel_rfl
example : verify {(trial true) with entries := [⟨.number .infinity,.first⟩,q]} = false := by kernel_rfl
example : verify {(trial true) with overrides := []} = false := by kernel_rfl
example : read "var badEntries=[['-0','x'],[1,ta[0]]];" =
    some (.entries false [⟨.string .minusZero,.text [120]⟩,⟨.number .second,.first⟩]) := by kernel_rfl
example : read "var badEntries=[['1.50','x']];" = none := by kernel_rfl
example : read "var badEntries=[[1,makeSpy(calls,'key','0')]];" = none := by kernel_rfl
example : (do
    let .ok ts := lexAll "i\n++){ " | none
    Read.post (← KeyedTable.Read.take [.word "i"] ts)) = none := by kernel_rfl
example : (do
    let .ok ts := lexAll "k <= 3 ? value : old" | none
    KeyedTable.Read.take [.word "k",.word "<=",.decimal 3,.word "?",.word "value",.colon,.word "old"] ts) =
      some [] := by kernel_rfl
example : read "for(var i=0;i<badEntries.length;i++){ta[0]=42;}" = none := by kernel_rfl
example : (do
    let .ok ts := lexAll "value === null || item !== 1 && f" | none
    let ts ← Read.strictEqual (← KeyedTable.Read.take [.word "value"] ts)
    KeyedTable.Read.take [.word "null",.word "||",.word "item",.word "!==",.decimal 1,
      .word "&&",.word "f"] ts) = some [] := by kernel_rfl
example : (do
    let .ok ts := lexAll "testWithAllTypedArrayConstructors((TA,makeCtorArg)=>{" | none
    TypedImmutableGate.Read.head ts) = some [] := by kernel_rfl
example : (Code.index .negZero) = none := by kernel_rfl
example : (Code.index .nan) = none := by kernel_rfl
example : (Code.index .posZero) = some 0 := by kernel_rfl

#print axioms JsProof.Test262.TypedImmutableSet.Staged.passOne
#print axioms JsProof.Test262.TypedImmutableSet.passOne
#print axioms JsProof.Test262.TypedImmutableSet.initial_child
#print axioms JsProof.Test262.TypedImmutableIndex.blocked
#print axioms JsProof.Test262.TypedImmutableIndex.send_unlocked
#print axioms JsProof.Test262.TypedImmutableIndex.own_unlocked

end JsProof.Test262.TypedImmutableSet.Unit
