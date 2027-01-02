import FlowClassRegExpUnicodeSymbol
import FlowClassRegExpUnicodeReturn

/-! Connect all three branches to the original effective source. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeMatch.MatcherFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (State World)
open StringScripts.StringFlow (V Code fire fires)
open RegExpCursor (Context prepare Prepared)
open RegExpCursor.CursorFlow (setup setup_iff)
open RegExpMatch.AccessFlow (path_effect resolves)
open Values (Text)
open RegExpItems (driver input start initial path)
open RegExpItems.ItemFlow (table table_valid Native native existsAt exists_effect present
  goals goals_iff goals_effect prepared_iff)
open RegExpUnicode (library)

open RegExpProtocol.ProtocolFlow (File file_iff)

def Complete : Program → Prop
  | .array p => ArrayTrace p
  | .query p => File .search query p
  | .replace r p => File .replace (replace r) p

theorem complete_iff {p} : Complete p ↔ Verified p := by
  cases p with
  | array => exact array_iff
  | query => exact file_iff query_iff
  | replace r => exact file_iff (replace_iff r)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpUnicodeMatch.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpUnicodeMatch.MatcherFlow
