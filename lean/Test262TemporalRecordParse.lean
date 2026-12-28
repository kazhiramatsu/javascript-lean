import Test262TemporalRecordAssertions

/-!
Link any negative assertion to the new calendar field value on the
same argument. Consume the whole source, including loop delimiters.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalRecord
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Operand Shared Ready)
open TemporalTypes (Part Bag Global TypeErrorInfo Clean Stored)
open TemporalWrong (Printable)
open TemporalText (Bound Expect)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

open TemporalLex (Reader word take arrow string family)
open TemporalTypes.Read (same)
open TemporalText.Read (expected many)
open TemporalInfinity (mark)
namespace Parser

def failure (s : Site) (b : Option Fixture) (ts : Tokens) : Option (Attempt × Tokens) := do
  let (false,t) ← TemporalInvalid.Read.beginAssert ts | none
  let (site,a,t) ← TemporalInvalid.Read.site b t
  guard (same s site)
  let (_,t) ← string (← take [.comma] t)
  return (a,← take [.rp,.semi] t)

def change (s : Site) (b : Option Fixture) (ts : Tokens) : Option (Option Change × Tokens) := do
  if let some t := take [.word "arg",.dot,.word "calendar",.eq] ts then
    let (id,t) ← string t
    let (a,t) ← failure s b (← take [.semi] t)
    if let some (a',t) := failure s b t then return (some ⟨id,[a,a']⟩,t)
    return (some ⟨id,[a]⟩,t)
  return (none,ts)

def read (ts : Tokens) : Option Program := do
  let (pre,t) ← setup ts
  let (site,calls,t) ← steps pre t
  let (after,t) ← change site pre.fixture t
  match pre.names with
  | .once _ => guard t.isEmpty
  | .loop _ =>
    let [] ← take [.rc] t | none
    pure ()
  return ⟨site,pre.fixture,pre.names,pre.fields,calls,after⟩

end Parser

abbrev parse := Parser.read

end JsProof.Test262.TemporalRecord
