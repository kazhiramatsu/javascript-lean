import Test262TemporalOverflow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflow.Control

private def inspect (source : String) : Option Bool := do
  let .ok ts := lexAll source | none
  let program ← parse ts
  return check program

private def attempt (list call : String) :=
  "const badOverflows=[" ++ list ++ "];for(const overflow of badOverflows){" ++
    "assert.throws(RangeError,()=>" ++ call ++ ",{overflow}));}"

private def month (day list : String) :=
  inspect ("const date=new Temporal.PlainDate(2024,5,1);" ++
    attempt list ("date.with({day:" ++ day ++ "}"))

theorem rejects : month "8" "'bad','reject\\0','constra\\u0131n'" = some true := by kernel_rfl
theorem accepted_reject : month "8" "'bad','reject'" = some false := by kernel_rfl
theorem accepted_constrain : month "8" "'constrain'" = some false := by kernel_rfl
theorem earlier_range : month "0" "'bad'" = some false := by kernel_rfl
theorem empty : month "8" "" = some false := by kernel_rfl

private def subtract (init operand : String) :=
  inspect ("const date=new Temporal.PlainYearMonth(1989,4);" ++ init ++
    attempt "'x'" ("date.subtract(" ++ operand))

theorem copied : subtract "const duration=new Temporal.Duration(1);" "duration" =
    some true := by kernel_rfl
theorem missing : subtract "" "duration" = some false := by kernel_rfl
theorem inline_amount : subtract "" "{months:1}" = some true := by kernel_rfl
theorem invalid_amount : subtract "" "{months:1,days:-1}" = some false := by kernel_rfl
theorem unused_but_throws :
    subtract "const duration=new Temporal.Duration(1,-1);" "{months:1}" = some false := by kernel_rfl

private def create (values call : String) :=
  inspect ("const validValues=[" ++ values ++ "];const badOverflows=['bad','no'];" ++
    "for(const value of validValues){for(const overflow of badOverflows){" ++
    "assert.throws(RangeError,()=>Temporal.PlainDate.from(" ++ call ++ ",{overflow}));}}")

theorem product :
    create "'2020-04-23',{year:2019,month:12,day:1},new Temporal.PlainDate(1999,12,4)" "value" =
      some true := by kernel_rfl
theorem empty_outer : create "" "value" = some false := by kernel_rfl
theorem invalid_text : create "'2023-12-24','unknown'" "value" = some false := by kernel_rfl
theorem wrong_name : create "'2022-06-14'" "overflow" = none := by kernel_rfl
theorem missing_date : create "{month:3}" "value" = some false := by kernel_rfl

end JsProof.Test262.TemporalOverflow.Control

#print axioms JsProof.Test262.TemporalOverflow.reads
#print axioms JsProof.Test262.TemporalOverflow.Reads.failed
#print axioms JsProof.Test262.TemporalOverflow.Reads.invalid
#print axioms JsProof.Test262.TemporalOverflow.rejectAt
#print axioms JsProof.Test262.TemporalOverflow.Held.later
#print axioms JsProof.Test262.TemporalOverflow.make
#print axioms JsProof.Test262.TemporalOverflow.Backed.later
#print axioms JsProof.Test262.TemporalOverflow.evaluate
#print axioms JsProof.Test262.TemporalOverflow.access
#print axioms JsProof.Test262.TemporalOverflow.convert
#print axioms JsProof.Test262.TemporalOverflow.load
#print axioms JsProof.Test262.TemporalOverflow.Context.later
#print axioms JsProof.Test262.TemporalOverflow.invoke
#print axioms JsProof.Test262.TemporalOverflow.loop
#print axioms JsProof.Test262.TemporalOverflow.keepOptions
#print axioms JsProof.Test262.TemporalOverflow.nest
#print axioms JsProof.Test262.TemporalOverflow.present
#print axioms JsProof.Test262.TemporalOverflow.refer
#print axioms JsProof.Test262.TemporalOverflow.method
#print axioms JsProof.Test262.TemporalOverflow.factory
#print axioms JsProof.Test262.TemporalOverflow.checked
#print axioms JsProof.Test262.TemporalOverflow.verified
#print axioms JsProof.Test262.TemporalOverflow.realized
#print axioms JsProof.Test262.TemporalOverflow.pass
#print axioms JsProof.Test262.TemporalOverflow.Control.rejects
#print axioms JsProof.Test262.TemporalOverflow.Control.accepted_reject
#print axioms JsProof.Test262.TemporalOverflow.Control.accepted_constrain
#print axioms JsProof.Test262.TemporalOverflow.Control.earlier_range
#print axioms JsProof.Test262.TemporalOverflow.Control.empty
#print axioms JsProof.Test262.TemporalOverflow.Control.copied
#print axioms JsProof.Test262.TemporalOverflow.Control.missing
#print axioms JsProof.Test262.TemporalOverflow.Control.inline_amount
#print axioms JsProof.Test262.TemporalOverflow.Control.invalid_amount
#print axioms JsProof.Test262.TemporalOverflow.Control.unused_but_throws
#print axioms JsProof.Test262.TemporalOverflow.Control.product
#print axioms JsProof.Test262.TemporalOverflow.Control.empty_outer
#print axioms JsProof.Test262.TemporalOverflow.Control.invalid_text
#print axioms JsProof.Test262.TemporalOverflow.Control.wrong_name
#print axioms JsProof.Test262.TemporalOverflow.Control.missing_date
