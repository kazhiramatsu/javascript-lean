import Test262IntlTemporalEra

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace JsProof.Test262.IntlTemporalEra.Tests
open Objects.Intl.TemporalEra
open Objects.Intl.Options (ascii)

def single : Form := ⟨false,false⟩
def many : Form := ⟨true,true⟩
def pairText : Form := ⟨true,false⟩

def accept (m : Form) (k : Subject) (s : String) : Bool :=
  match lexAll s with
  | .ok ts => match checked m k ts with
    | some (z,[]) => decide (z = expected m k)
    | _ => false
  | _ => false

example : accept single (.plain .time)
  "assert(formatter.format(new Temporal.PlainTime(14,46)).startsWith('2'),'formatting a PlainTime should work');" =
  true := by kernel_rfl
example : accept single (.plain .time)
  "assert(formatter.format(new Temporal.PlainTime(14,46)).startsWith('14'),'formatting a PlainTime should work');" =
  false := by kernel_rfl
example : accept many (.plain .monthDay)
  "assert(!checkEra(formatter.formatRangeToParts(new Temporal.PlainMonthDay(11,4,'gregory'),new Temporal.PlainMonthDay(11,14,'gregory'))),'formatting a PlainMonthDay should work');" =
  true := by kernel_rfl
example : accept many .instant
  "assert(checkEra(formatter.formatRangeToParts(new Temporal.Instant(0n),new Temporal.Instant(1000000000n))),'formatting an Instant should work');" =
  true := by kernel_rfl
example : accept many .instant
  "assert(checkEra(formatter.formatRangeToParts(new Temporal.Instant(0),new Temporal.Instant(1000000000n))),'formatting an Instant should work');" =
  false := by kernel_rfl

def helper (gap : String) :=
  "const formatter=new Intl.DateTimeFormat(['en'],{era:'narrow'});function checkEra(parts) {for(let part of parts){if(part.type==='era'&&part.value.startsWith('A')) return" ++
    gap ++ "true;}return false;}"
def acceptsHelper (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (header many ts).isSome
  | _ => false

example : acceptsHelper (helper " ") = true := by kernel_rfl
example : acceptsHelper (helper "\n") = false := by kernel_rfl

example : verify ⟨many,[.era true,.era true,.era false,.era false,.era true,.era true]⟩ = true :=
  by kernel_rfl
example : verify ⟨many,[.era true,.era true,.era true,.era false,.era true,.era true]⟩ = false :=
  by kernel_rfl
example : verify ⟨pairText,[.begins (ascii "11"),.begins (ascii "11"),.begins (ascii "11"),
    .begins (ascii "2"),.begins (ascii "11"),.legacySame]⟩ = false := by kernel_rfl

example (p : Objects.Intl.DateCollapse.Policy) (digits : p.digits = none)
    (full : Objects.Intl.DateCollapse.gap p = false) :
    Objects.Intl.DateCollapse.collapses p (epoch 0) (epoch 1) ≠ true :=
  fun hit => Bool.noConfusion (full.symm.trans ((cancels p digits).mp hit))

end JsProof.Test262.IntlTemporalEra.Tests

#print axioms JsProof.Test262.IntlTemporalEra.passBoth
#print axioms JsProof.Test262.IntlTemporalEra.verified
