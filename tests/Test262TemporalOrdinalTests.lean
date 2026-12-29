import Test262TemporalOrdinal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
namespace JsProof.Test262.TemporalOrdinal.Control
open Objects.Temporal Objects.Temporal.Civil GeneratorMeta

def sample : Program := ⟨⟨⟨.chinese,.dateTime⟩,2023,3,none⟩,false,ascii "P1Y2M",1⟩
def branch (k : CalendarYear.Kind) (back : Bool) :=
  {sample with params := ⟨.hebrew,k⟩, year := 5784, month := 6, sub := back}

theorem separated : verify sample := by kernel_rfl
theorem earlier : verify (branch .yearMonth true) := by kernel_rfl
theorem later : verify (branch .zoned false) := by kernel_rfl
theorem plain : verify (branch .date true) := by kernel_rfl
theorem atNoon : verify {branch .zoned false with hour := some 12} := by kernel_rfl
theorem endOfDay : verify {sample with hour := some 23} := by kernel_rfl
theorem nextDay : verify {sample with hour := some 24} = false := by kernel_rfl
theorem regularMonth : verify {sample with month:=2} = false := by kernel_rfl
theorem sameYear : verify {sample with period:=ascii "P0Y13M"} = false := by kernel_rfl
theorem secondMatters : verify {sample with years:=0} = false := by kernel_rfl
theorem invalidDuration : verify {sample with period:=ascii "P1Y2M3W"} = false := by kernel_rfl
theorem badOrdinal : verify {sample with month:=14} = false := by kernel_rfl
theorem nonLeapYear : verify {sample with year:=2024} = false := by kernel_rfl
theorem noPlan : verify {sample with year:=1350} = false := by kernel_rfl

def test (m : String) (src : String) (o := "reject") :=
  "assert.throws(RangeError,() => instance." ++ m ++ "(" ++ src ++
    ", { overflow: '" ++ o ++ "' }), 'bad month');"
def text (a b : String) :=
  "const instance=Temporal.PlainDateTime.from({calendar:'chinese',year:2023,month:3,day:1});" ++
  a ++ "const oneYear=new Temporal.Duration(1);" ++ b
def one := test "add" "'P1Y2M'"
def two := test "add" "oneYear"
def accept (s : String) : Bool :=
  match lexAll s with
  | .error _ => false
  | .ok ts => match parse ts with | none => false | some p => verify p

theorem whole : accept (text one two) := by kernel_rfl
theorem wrongCall : accept (text one (test "subtract" "oneYear")) = false := by kernel_rfl
theorem wrongOption : accept (text one (test "add" "oneYear" "constrain")) = false :=
    by kernel_rfl
theorem tdz : accept (text two one) = false := by kernel_rfl
theorem noSecond : accept (text one "") = false := by kernel_rfl
theorem tail : accept (text one two ++ "work();") = false := by kernel_rfl
theorem extra : accept (text one (test "add" "oneYear, {}")) = false := by kernel_rfl

end JsProof.Test262.TemporalOrdinal.Control

#print axioms JsProof.Test262.TemporalOrdinal.sameDay
#print axioms JsProof.Test262.TemporalOrdinal.family
#print axioms JsProof.Test262.TemporalOrdinal.parsed
#print axioms JsProof.Test262.TemporalOrdinal.absent
#print axioms JsProof.Test262.TemporalOrdinal.Missing.independent
#print axioms JsProof.Test262.TemporalOrdinal.facts
#print axioms JsProof.Test262.TemporalOrdinal.recovered
#print axioms JsProof.Test262.TemporalOrdinal.Holds.keep
#print axioms JsProof.Test262.TemporalOrdinal.opened
#print axioms JsProof.Test262.TemporalOrdinal.rejected
#print axioms JsProof.Test262.TemporalOrdinal.runs
#print axioms JsProof.Test262.TemporalOrdinal.verified
#print axioms JsProof.Test262.TemporalOrdinal.pass
#print axioms JsProof.Test262.TemporalOrdinal.Control.separated
#print axioms JsProof.Test262.TemporalOrdinal.Control.earlier
#print axioms JsProof.Test262.TemporalOrdinal.Control.later
#print axioms JsProof.Test262.TemporalOrdinal.Control.plain
#print axioms JsProof.Test262.TemporalOrdinal.Control.regularMonth
#print axioms JsProof.Test262.TemporalOrdinal.Control.sameYear
#print axioms JsProof.Test262.TemporalOrdinal.Control.secondMatters
#print axioms JsProof.Test262.TemporalOrdinal.Control.invalidDuration
#print axioms JsProof.Test262.TemporalOrdinal.Control.badOrdinal
#print axioms JsProof.Test262.TemporalOrdinal.Control.nonLeapYear
#print axioms JsProof.Test262.TemporalOrdinal.Control.noPlan
#print axioms JsProof.Test262.TemporalOrdinal.Control.whole
#print axioms JsProof.Test262.TemporalOrdinal.Control.wrongCall
#print axioms JsProof.Test262.TemporalOrdinal.Control.wrongOption
#print axioms JsProof.Test262.TemporalOrdinal.Control.tdz
#print axioms JsProof.Test262.TemporalOrdinal.Control.noSecond
#print axioms JsProof.Test262.TemporalOrdinal.Control.tail
#print axioms JsProof.Test262.TemporalOrdinal.Control.extra
#print axioms JsProof.Test262.TemporalOrdinal.Control.atNoon
#print axioms JsProof.Test262.TemporalOrdinal.Control.endOfDay
#print axioms JsProof.Test262.TemporalOrdinal.Control.nextDay
