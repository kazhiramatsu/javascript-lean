import Test262IntlZoneCase

set_option Elab.async false
set_option backward.match.sparseCases false
open JsProof.Test262 JsProof.Objects

namespace IntlZoneCaseExamples
open IntlZoneCase
open Intl.ZoneCase
open Intl.Options (ascii)

example : nameOK "Area/City_Number+5" = true := by kernel_rfl
example : nameOK "Continent/Site\",...other,\"" = false := by kernel_rfl
example : Cell.safe (.trivia "  // a comment") = true := by kernel_rfl
example : Cell.safe (.trivia "  // comment\nbadCall()") = false := by kernel_rfl
example : Cell.safe (.trivia "  /* open") = false := by kernel_rfl
example : accepts front "const timeZoneIdentifiers = [" = true := by kernel_rfl
example : accepts front "const timeZoneIdentifiers = [," = false := by kernel_rfl
example : accepts back "];" = false := by kernel_rfl
example : Cell.safe (.trivia "  \"X\", return;") = false := by kernel_rfl
example : starts leading [short,long] = false := by kernel_rfl
example : merged [long,long,short] [short,long] = [long,short] := by kernel_rfl
example : List.length first * 3 = 66 := count
example {xs} {cat : Intl.Catalogue.Zones xs} (older : Older cat) :
    Until cat (merged (leading ++ [short]) xs) 66 := failure older ⟨[short],rfl⟩

end IntlZoneCaseExamples

#print axioms JsProof.Test262.IntlZoneCase.both
#print axioms JsProof.Test262.IntlZoneCase.verified
#print axioms JsProof.Objects.Intl.ZoneCase.all
#print axioms JsProof.Objects.Intl.ZoneCase.exactly
#print axioms JsProof.Objects.Intl.ZoneCase.failure
#print axioms JsProof.Objects.Intl.ZoneCase.untilAlias
#print axioms JsProof.Objects.Intl.ZoneCase.count
#print axioms JsProof.Objects.Intl.ZoneCase.persists
#print axioms JsProof.Objects.Intl.ZoneCase.changes
