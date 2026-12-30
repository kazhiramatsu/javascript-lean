import Test262IntlLocaleLegacyCases
import Test262IntlLocaleCut
import Test262IntlDateFractionSyntax

/-!
Read the complete sequence, including the conditional suffix sort and
all chained receivers. Only two precise regex literals are permitted, in
two positions. Slash comments are still handled by the shared lexer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleLegacy
open Values Objects


open Intl.Options (ascii)
open IntlDateFraction (extra take)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme




open Intl.LocaleLegacy (Row)
def testVariant := "/^[a-z0-9]{5,8}|[0-9][a-z0-9]{3}$/i"
def endVariants := "/(-([a-z0-9]{5,8}|[0-9][a-z0-9]{3}))+$/i"

def next : IntlLocaleCut.Step := fun line c cs =>
  match c,cs with
  | '/', '^'::_ => extra testVariant (c::cs)
  | '/', '('::_ => extra endVariants (c::cs)
  | '=', '>'::_ => if line then none else Runtime.Lex.read false line c cs
  | _,_ => Runtime.Lex.read false line c cs

def lexAll := IntlLocaleCut.lexAll next

def string (s : String) := Lexeme.str (ascii s)

def create (v : Lexeme) : Words :=
  [.word "new",.word "Intl",.dot,.word "Locale",.lp,v,.rp]



def call (name : String) : Words := [.dot,.word name,.lp,.rp]


def literal (name : String) (xs : List String) : Words :=
  [.word "const", .word name,.eq,.lb] ++
    xs.flatMap (fun s => [string s,.comma]) ++ [.rb,.semi]

def positive (r : Row) : Words :=
  [.lc,.word "tag",.colon,string r.input.text,.comma,.word "canonical",.colon,string r.ordinary,.comma] ++
  (match r.maximal with
    | none => []
    | some name => [.word "maximized",.colon,string name,.comma]) ++ [.rc,.comma]

def regularName := "regularGrandfathered"
def initial : Words := [.word "const",.word regularName,.eq,.lb] ++
  regular.flatMap positive ++ [.rb,.semi]

def each (name list : String) : Words :=
  [.word "for",.lp,.word "const",.word name,.word "of",.word list,.rp,.lc]

def rejects (name : String) : Words := each "tag" name ++
  [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp,.arrow] ++
  create (.word "tag") ++ [.rp,.semi,.rc]

def first := "irregularGrandfathered"
def second := "regularGrandfatheredWithExtLang"

def aliases (defaults : Bool) : Words :=
  [.word "for",.lp,.word "const",.lc,.word "tag",.comma,.word "canonical"] ++
  (if defaults then [.comma,.word "maximized",.eq,.word "canonical",
     .comma,.word "minimized",.eq,.word "canonical"] else []) ++
  [.rc,.word "of",.word regularName,.rp,.lc]

def chains (extended : Bool) : Words :=
  let norm := if extended then "canonicalWithExtra" else "canonical"
  let big := if extended then "canonicalMax" else "maximized"
  let small := if extended then "canonicalMin" else "minimized"
  let large := call "maximize"
  let tiny := call "minimize"
  let assertion := fun (ops : Words) (answer msg : String) =>
    [.word "assert",.dot,.word "sameValue",.lp,.word "loc"] ++ ops ++ call "toString" ++
    [.comma,.word answer] ++ (if extended then [] else [.comma,string msg]) ++ [.rp,.semi]
  assertion [] norm "canonical" ++
  assertion large big "maximized once" ++ assertion (large++large) big "maximized twice" ++
  assertion tiny small "minimized once" ++ assertion (tiny++tiny) small "minimized twice" ++
  assertion (large++tiny) small "maximized then minimized" ++
  assertion (tiny++large) big "minimized then maximized"

def makeBase : Words :=
  aliases true ++ [.word "const",.word "loc",.eq] ++ create (.word "tag") ++ [.semi] ++
  chains false ++ [.rc]

def stripPrivate (name op : String) : Words :=
  [.word "const",.word name,.eq,.word "new",.word "Intl",.dot,.word "Locale",.lp,
    .word "canonical",.plus,.word "priv",.rp] ++ call op ++ call "toString" ++
  [.dot,.word "slice",.lp,.number 0,.comma,.minus,.word "priv",.dot,.word "length",.rp,.semi]

def joined (name value : String) : Words :=
  [.word "let",.word name,.eq,.word value,.plus,string "-",.plus,.word "extra",.semi]

def reorder (name : String) : Words :=
  [.word name,.eq,.word "sorted",.lp,.word name,.rp,.semi]

def sorting : Words :=
  [.word "if",.lp,.word testVariant,.dot,.word "test",.lp,.word "extra",.rp,.rp,.lc,
    .word "const",.word "sorted",.eq,.word "s",.arrow,.word "s",.dot,.word "replace",.lp,
    .word endVariants,.comma,.word "m",.arrow,.word "m",.dot,.word "split",.lp,string "-",.rp] ++
   call "sort" ++ [.dot,.word "join",.lp,string "-",.rp,.rp,.semi] ++
   reorder "canonicalWithExtra" ++ reorder "canonicalMax" ++ reorder "canonicalMin" ++ [.rc]

def withExtras : Words := aliases false ++
  [.word "const",.word "priv",.eq,string "-x-0",.semi] ++
  stripPrivate "tagMax" "maximize" ++ stripPrivate "tagMin" "minimize" ++
  each "extra" "extras" ++ [.word "const",.word "loc",.eq,.word "new",.word "Intl",.dot,
    .word "Locale",.lp,.word "tag",.plus,string "-",.plus,.word "extra",.rp,.semi] ++
  joined "canonicalWithExtra" "canonical" ++ joined "canonicalMax" "tagMax" ++
  joined "canonicalMin" "tagMin" ++ sorting ++ chains true ++ [.rc,.rc]

def body := literal first early ++ rejects first ++ initial ++ makeBase ++
  literal second late ++ rejects second ++ literal "extras" extras ++ withExtras

def parse (ts : Tokens) : Option Program := do
  let [] ← take body ts | none
  return .exercise
end JsProof.Test262.IntlLocaleLegacy
