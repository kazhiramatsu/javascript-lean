import Test262IntlTemporalWeekdayStrings
import Test262IntlTemporalWeekdayParts

/-!
The shared formatter is followed by a calendar array in range
programs and the first PlainDate construction in single programs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalWeekday
open Values (Text Number)
open Objects


open Intl.TemporalLimit (Calendar Shape)
open Intl.TemporalWeekday
open Intl.Options (ascii)
open IntlTemporalEra (Form)

open IntlDateFraction (take immediate)
open JsProof.Test262.Runtime (Lexeme)
open IntlTemporalLimit (operand name assign boundName)

def parse (ts : Tokens) : Option Program := do
  let t ← formatter false ts
  match array false t with
  | some (names,t) => intervalText names t <|> intervalParts names t
  | none => singleText t <|> singleParts t

def useShort (m : Form) := !m.parts && !m.range

def Claims (p : Program) :=
  p.long = names false ∧ p.short = (if useShort p.form then names true else []) ∧
    p.lowDay = day false ∧ p.highDay = day true

def verify (p : Program) :=
  decide (p.long = names false ∧ p.short = (if useShort p.form then names true else []) ∧
    p.lowDay = day false ∧ p.highDay = day true)

end JsProof.Test262.IntlTemporalWeekday
