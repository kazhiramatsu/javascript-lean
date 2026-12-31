import Test262IntlDayPeriod

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.IntlDayPeriod.Tests
open Objects.Intl.DayPeriod
open PromiseMethod (take)
open Objects.Intl.Options (ascii)

def normal : Durations := ⟨0,11,0,4,2,2⟩
def wrap : Durations := ⟨5,6,0,4,2,2⟩
example : normal.count = 24 := by kernel_rfl
example : wrap.count = 24 := by kernel_rfl
example : before (timeline .long normal) 0 = some night := midnight _ _
example : Objects.ArrayJoin.item (timeline .narrow wrap) 0 = some night := by kernel_rfl
example : Objects.ArrayJoin.item (timeline .narrow wrap) 12 = some (ascii "n") := by kernel_rfl
example : Output 0 morning := everyHour (r:=normal) (by kernel_rfl) .short (by kernel_rfl)
example : Output 12 (ascii "n") := everyHour (r:=wrap) (by kernel_rfl) .narrow (by kernel_rfl)
example : changes night (timeline .short wrap) = edges .short := transitions _ _
example : follows (names .short) (morning,night) = false := by kernel_rfl
example : follows (names .short) (morning,ascii "n") = false := by kernel_rfl
example : missing (names .long) [night,ascii "other"] = [ascii "other"] := by kernel_rfl
example : arrayAt [night,morning] (-3) = none := by kernel_rfl
example : arrayAt [night,morning] (-2) = some night := by kernel_rfl
example : arrayAt [night,morning] 2 = none := by kernel_rfl
example (w : Width) (b) : Passed ⟨names w,w,w,b⟩ :=
  verified (by rw [verify]; exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,decide_eq_true rfl⟩)
example : verify ⟨names .long,.narrow,.narrow,true⟩ = false := by kernel_rfl
example : verify ⟨names .short,.short,.long,false⟩ = false := by kernel_rfl

def reads (r : Tokens → Option Tokens) (s : String) :=
  match lexAll s with
  | .ok ts => match r ts with | some [] => true | _ => false
  | _ => false

example : reads loop "for(var h=0; h<24; h/* ! */++) {" = true := by kernel_rfl
example : reads loop "for(var h=0; h<24; h/*\n*/++) {" = false := by kernel_rfl
example : reads loop "for(var h=0; h<23; h++) {" = false := by kernel_rfl
example : reads (noLine (.word "value")) "/*\r*/value" = false := by kernel_rfl
example : reads (take (test [.number 0] [.number 1] "literal part type. "))
    "assert.sameValue(0,1,`literal part type. ${message}`);" = true := by kernel_rfl
example : reads (take (test [.number 0] [.number 1] "literal part type. "))
    "assert.sameValue(0,1,`literal part type. ${message.foo}`);" = false := by kernel_rfl
example : reads (take remainder) "((h % 12) || 12)" = true := by kernel_rfl
example : reads (take remainder) "((h % 12) || 0)" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlDayPeriod.passBoth
#print axioms JsProof.Test262.IntlDayPeriod.verified
#print axioms JsProof.Objects.Intl.DayPeriod.canonical
#print axioms JsProof.Objects.Intl.DayPeriod.chronological
#print axioms JsProof.Objects.Intl.DayPeriod.everyHour

end JsProof.Test262.IntlDayPeriod.Tests
