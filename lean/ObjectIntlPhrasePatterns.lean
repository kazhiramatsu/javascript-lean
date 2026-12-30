import ObjectIntlPhraseForm

/-!
CLDR 49 main/en.xml and main/pl.xml date-field data. Reduced
to the surrounding words for the supported locales and styles.
The Polish narrow form inherits all but two entries from short.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Phrase
open Values (Text)
open Options (ascii)

def longPL : UnitId → Inflected
  | .second => ⟨[115,101,107,117,110,100,281],ascii "sekundy",ascii "sekund",ascii "sekundy"⟩
  | .minute => ⟨[109,105,110,117,116,281],ascii "minuty",ascii "minut",ascii "minuty"⟩
  | .hour => ⟨[103,111,100,122,105,110,281],ascii "godziny",ascii "godzin",ascii "godziny"⟩
  | .day => ⟨[100,122,105,101,324],ascii "dni",ascii "dni",ascii "dnia"⟩
  | .week => ⟨[116,121,100,122,105,101,324],ascii "tygodnie",ascii "tygodni",ascii "tygodnia"⟩
  | .month => ⟨[109,105,101,115,105,261,99],[109,105,101,115,105,261,99,101],[109,105,101,115,105,281,99,121],[109,105,101,115,105,261,99,97]⟩
  | .quarter => ⟨[107,119,97,114,116,97,322],[107,119,97,114,116,97,322,121],[107,119,97,114,116,97,322,243,119],[107,119,97,114,116,97,322,117]⟩
  | .year => ⟨ascii "rok",ascii "lata",ascii "lat",ascii "roku"⟩

def shortPL : UnitId → Inflected
  | .second => .all (ascii "sek.")
  | .minute => .all (ascii "min")
  | .hour => .all (ascii "godz.")
  | .day => longPL .day
  | .week => ⟨ascii "tydz.",ascii "tyg.",ascii "tyg.",ascii "tyg."⟩
  | .month => .all (ascii "mies.")
  | .quarter => .all (ascii "kw.")
  | .year => longPL .year

def narrowPL : UnitId → Inflected
  | .second => .all (ascii "s")
  | .hour => .all (ascii "g.")
  | u => shortPL u

def shortEN (u : UnitId) (single : Bool) : Text :=
  match u with
  | .second => ascii "sec."
  | .minute => ascii "min."
  | .hour => ascii "hr."
  | .day => if single then ascii "day" else ascii "days"
  | .week => ascii "wk."
  | .month => ascii "mo."
  | .quarter => if single then ascii "qtr." else ascii "qtrs."
  | .year => ascii "yr."

def noun (l : Layout) (u : UnitId) (q : Sample) : Text :=
  let cat := cardinal l.pl q
  match l with
  | .polish => (longPL u).choose cat
  | .polishShort => (shortPL u).choose cat
  | .narrow => (narrowPL u).choose cat
  | .englishShort => shortEN u (decide (cat = .one))
  | .english | .automatic => if cat = .one then u.word else u.word ++ [115]

def pattern (l : Layout) (u : UnitId) (q : Sample) : List Relative.Chunk :=
  let label := 32 :: noun l u q
  if q.negative then [.number,.literal (label ++ if l.pl then ascii " temu" else ascii " ago")]
  else [.literal (if l.pl then ascii "za " else ascii "in "),.number,.literal label]

def exception (l : Layout) (u : UnitId) (q : Sample) :=
  if l = .automatic then special u q else none

end JsProof.Objects.Intl.Phrase
