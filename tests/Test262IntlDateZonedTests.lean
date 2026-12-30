import Test262IntlDateZoned

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 650000
namespace JsProof.Test262.IntlDateZoned.Checks
open Objects Values

def decode (s : String) : Option Program :=
  match lexAll s with
  | .ok t => parse t
  | .error _ => none

def start (spread name : String) := "const formatter=new Intl.DateTimeFormat();const{timeZone," ++
  spread ++ "options}=formatter.resolvedOptions();const " ++ name ++
  "=new Temporal.ZonedDateTime(42n,timeZone);assert.sameValue(typeof " ++ name ++
  ".toLocaleString(undefined,options),'string','toLocaleString() with same options succeeds');"

def check (m args line : String) := "assert.throws(TypeError,()" ++ line ++ "=>formatter." ++ m ++
  "(" ++ args ++ "),'" ++ m ++ "() does not support Temporal.ZonedDateTime');"

def two (sep n args m line : String) := start sep "datetime1" ++
  "const datetime2=new Temporal.ZonedDateTime(" ++ n ++ ",timeZone);" ++ check m args line

example : decode (start "..." "datetime" ++ check "format" "datetime" "") =
    some ⟨42,none,false⟩ := by rfl
example : decode (start "..." "datetime" ++ check "formatToParts" "datetime" "") =
    some ⟨42,none,true⟩ := by rfl
example : decode (two "..." "2_8_3n" "datetime1,datetime2" "formatRangeToParts" "") =
    some ⟨42,some 283,true⟩ := by rfl
example : decode (two "..." "3_678_000_001n" "datetime1,datetime2" "formatRange" "") =
    some ⟨42,some 3678000001,false⟩ := by rfl
example : decode (two ".. ." "4n" "datetime1,datetime2" "formatRange" "") = none := by rfl
example : decode (two "..." "4n" "datetime2,datetime1" "formatRange" "") = none := by rfl
example : decode (two "..." "4n" "datetime1,datetime2" "formatRange" "/*\n*/") = none := by rfl
example : decode (two "..." "1__5n" "datetime1,datetime2" "formatRange" "") = none := by rfl
example : decode (two "..." "0_5n" "datetime1,datetime2" "formatRange" "") = none := by rfl
example : decode (two "..." "1_n" "datetime1,datetime2" "formatRange" "") = none := by rfl
example : Passed ⟨42,some 0,false⟩ := verified (by rfl)
example : verify ⟨42,some 8640000000000000000001,true⟩ = false := by rfl
example (q : Intl.DateZoned.Snapshot) :
    Temporal.LocaleFormat.create .zonedDateTime .system (Intl.DateZoned.fieldsOf q.all) = none :=
  (Intl.DateZoned.compatible_request q).withTimeZone
example (w : Temporal.World Unit) (x : Int) (i) (live : w.internal i = some (.zonedUTC x))
    (ops : Strings.Ops Unit) (s id) :
    runOne true s id ops w (.object i) (fun _ h => some (.normal (),h)) ≠ some (.normal (),w.heap) := by
  rw [one_rejected live];intro bad;cases bad

#print axioms JsProof.Test262.IntlDateZoned.passBoth
#print axioms JsProof.Objects.Intl.DateZoned.taken
#print axioms JsProof.Objects.Intl.DateZoned.visible
#print axioms JsProof.Objects.Intl.DateZoned.range
end JsProof.Test262.IntlDateZoned.Checks
