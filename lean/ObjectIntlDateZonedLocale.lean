import ObjectIntlDateZonedCopy
import ObjectTemporalLocaleFormatHost

/-!
Temporal §15.11.8.1. The ISO calendar permits conversion via Instant even if the formatter selects Gregorian. An explicit timeZone in the rest object would invalidate the request. Keep all text choices abstract and permit the host to depend on all selected numeric widths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateZoned
open Values (Text)
open Temporal (Payload World)
open Temporal.LocaleFormat
open Options (field ascii)

def fieldsOf (rows : Fields) : Temporal.LocaleFormat.Options :=
  let keys := (record rows).own
  {zone := if (keys (field "timeZone")).isSome then some .utc else none
   components := ([("year",Part.year),("month",.month),("day",.day)] :
     List (String × Part)).filterMap fun (k,p) =>
       if (keys (field k)).isSome then some p else none}

def request : Temporal.LocaleFormat.Request := ⟨.system,false,.utc,.components date⟩
def localized (env : Host) (rows : Fields) (ns : Int) :=
  (create .zonedDateTime .system (fieldsOf rows)).map fun req =>
    value (format env req (.zonedUTC ns))

structure Compatible (q : Snapshot) : Prop where
  rest : Taken q
  created : create .zonedDateTime .system (fieldsOf q.rest) = some request
  withTimeZone : create .zonedDateTime .system (fieldsOf q.all) = none
  calendar : ∀ env, compatible env .zonedDateTime .iso request
  asInstant : ∀ env ns, localized env q.rest ns = some (value (format env request (.instant ns)))

theorem compatible_request (q : Snapshot) : Compatible q :=
  ⟨taken q,rfl,rfl,fun env => compatible_of_accepts env (f:=.zonedDateTime) (c:=.iso) (q:=request) rfl,fun _ _ => rfl⟩

def display (env : Host) (q : Snapshot) (w : World S) (i : ObjectId) : Option Value :=
  match w.internal i with
  | some (.zonedUTC ns) => localized env q.rest ns
  | _ => none

theorem visible (env : Host) (q : Snapshot) {w : World S} {i : ObjectId} {ns : Int}
    (live : w.internal i = some (.zonedUTC ns)) :
    display env q w i = some (value (format env request (.instant ns))) := by
  rw [display,live]
  exact (compatible_request q).asInstant env ns

end JsProof.Objects.Intl.DateZoned
