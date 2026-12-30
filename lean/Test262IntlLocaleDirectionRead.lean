import Test262IntlLocaleDirectionCases
import Test262IntlDateFractionSyntax

/-!
Whole Script grammar for direct method observations and dense literal loops. Templates are limited to exact pure substitutions of the local strings. Nothing else inside a backtick token is accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleDirection
open Values Objects


open Intl.Options (ascii)
open IntlDateFraction (extra take)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def notationTag := "`${language}-${script}`"
def tagLocal := "${locale}"
def comment (tag : String) := "`with locale \"" ++ tag ++ "\"`"
def maxLabel := "`can't infer script for locale \"abcdefgh\" by adding likely subtags`"
def comparison := "`same direction as maximized locale, with locale \"${locale}\"`"
def missingLabel := "`maximized script is undefined for locale \"${locale}\"`"
def templates := [notationTag,comment tagLocal,maxLabel,comparison,missingLabel] ++
  Program.long.rows.map (fun r => comment r.tag.name)

def next (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '`',_ => templates.findSome? fun s => extra s (c::cs)
  | '|','|'::rest => some (.symbol (.word "||"),rest)
  | _,_ => Runtime.Lex.read false line c cs

def lex : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    let (p,tail) ← next line c cs
    let t ← lex fuel p.after tail
    return p.emit line t

def lexAll (s : String) : Result Tokens :=
  match lex (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported locale direction token"

def string (s : String) := Lexeme.str (ascii s)
def expected : Option Bool → Lexeme
  | none => .word "undefined"
  | some true => string "rtl"
  | some false => string "ltr"

def create (v : Lexeme) : Words :=
  [.word "new",.word "Intl",.dot,.word "Locale",.lp,v,.rp]
def access : Words := [.dot,.word "getTextInfo",.lp,.rp,.dot,.word "direction"]
def maximize : Words := [.dot,.word "maximize",.lp,.rp]
def compare (left right : Words) (msg : String) : Words :=
  [.word "assert",.dot,.word "sameValue",.lp] ++ left ++ [.comma] ++ right ++
    [.comma,.word msg,.rp,.semi]

def direct (r : Trial) : Words :=
  let v := match r.question with | .fixed v => v | _ => none
  compare (create (string r.tag.name) ++ access) [expected v] (comment r.tag.name)

def either (tag name : String) : Words :=
  [.word "var",.word name,.eq] ++ create (string tag) ++ access ++
  [.semi,.word "assert",.lp,.word name,.same,string "rtl",.word "||",.word name,.same,
    .word "undefined",.comma,string ("with locale '" ++ tag ++ "'"),.rp,.semi]

def array (name : String) (xs : List String) : Words :=
  [.word "const",.word name,.eq,.lb] ++ xs.flatMap (fun x => [string x,.comma]) ++ [.rb,.semi]

def each (x xs : String) : Words :=
  [.word "for",.lp,.word "let",.word x,.word "of",.word xs,.rp,.lc]

def inner (v : Lexeme) : Words := each "language" "languages" ++
  [.word "let",.word "locale",.eq,.word notationTag,.semi] ++
  compare (create (.word "locale") ++ access) [v] (comment tagLocal) ++ [.rc,.rc]

def unknown (xs : List String) : Words :=
  array "scripts" xs ++ array "languages" languages ++ each "script" "scripts" ++ inner (.word "undefined")

def paired : Words := array "languages" languages ++
  [.word "const",.word "scripts",.eq,.lc] ++
  known.flatMap (fun p => [.word p.1,.colon,expected (some p.2),.comma]) ++
  [.rc,.semi,.word "for",.lp,.word "let",.lb,.word "script",.comma,.word "direction",.rb,
    .word "of",.word "Object",.dot,.word "entries",.lp,.word "scripts",.rp,.rp,.lc] ++
  inner (.word "direction")

def inferred : Words := array "locales" (bare.map Intl.LocaleDirection.Tag.name) ++
  each "locale" "locales" ++ [.word "let",.word "loc",.eq] ++ create (.word "locale") ++
  [.semi,.word "let",.word "maximized",.eq,.word "loc"] ++ maximize ++
  [.semi,.word "let",.word "direction",.eq,.word "loc"] ++ access ++ [.semi] ++
  compare [.word "direction"] ([.word "maximized"] ++ access) comparison ++
  [.word "if",.lp,.word "maximized",.dot,.word "script",.same,.word "undefined",.rp,.lc] ++
  compare [.word "direction"] [.word "undefined"] missingLabel ++ [.rc,.rc]

def Program.body : Program → Words
  | .long => Program.long.rows.flatMap direct
  | .metadata => unknown special
  | .privateUse => unknown privateScripts
  | .missing => inferred
  | .present => paired
  | .unlisted => either "ar-Zxxx" "arDir" ++ either "ur-Aran" "urDir"
  | .max => compare (create (string base) ++ maximize ++ [.dot,.word "script"]) [expected none] maxLabel

def parse (ts : Tokens) : Option Program :=
  ([.long,.metadata,.privateUse,.missing,.present,.unlisted,.max] : List Program).find?
    (fun p => (take p.body ts).any List.isEmpty)

end JsProof.Test262.IntlLocaleDirection
