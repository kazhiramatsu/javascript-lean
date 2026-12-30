import Test262TemporalEraValidationRun

/-!
One kernel lemma per row bounds peak reduction space when each calendar
has its own 1900–2035 month-day search. The list constructors require the
original scenario, mode, head and entire remaining suffix.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEraValidation
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil EraValidation
open TemporalTypes (TypeErrorInfo Fault)
open TemporalInvalid (Realm Site)
open GeneratorMeta (ascii key str)
open TemporalLunarDelta (numeric present allRead)
open Objects.Intl hiding Request
open TemporalTypes (Global Caught)
open TemporalMonthBound (LiteralObject literal)
open TemporalMonthCap (Allocated Dense allocate)
open TemporalLunarDelta (Preserves)

theorem nil (g : Scenario) (yes : Bool) :
    ([] : List Row).all (checkRow g yes) = true := rfl

theorem cons (g : Scenario) (yes : Bool) (a : Row) (rs : List Row)
    (head : checkRow g yes a) (tail : rs.all (checkRow g yes)) :
    (a::rs).all (checkRow g yes) = true := by
  rw [List.all_cons,head,tail]
  rfl

theorem checked (p : Program) (form : shape p)
    (first : p.supported.all (checkRow p.scenario true))
    (second : p.other.all (checkRow p.scenario false)) : check p = true := by
  rw [check,form,first,second]
  rfl

structure Snapshot (body : String) where
  tokens : Tokens
  program : Program
  lexed : lexAll body = .ok tokens
  parsed : parse tokens = some program
  evaluated : check program = true

end JsProof.Test262.TemporalEraValidation
