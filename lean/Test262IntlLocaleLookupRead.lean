import Test262IntlLocaleLookupCases
import Test262IntlDateFractionSyntax

/-!
Match entire Scripts, including both locale loops and all observer arguments.
Only the displayed constant template fragments and a bound loop variable
substitution are admitted beyond the shared literal grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleLookup
open Values Objects


open Intl.Options (ascii)
open IntlDateFraction (extra take)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme


open Intl.LocaleLookup (Request)
def note (s : String) := "`with locale \"" ++ s ++ "\"`"
def localNote := note "${locale}"
def templates := [localNote,note long.name,note explicitCo.name,note explicitNu.name]
def next (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '`',_ => templates.findSome? fun s => extra s (c::cs)
  | '>',cs => some (.symbol (.word ">"),cs)
  | '<',cs => some (.symbol (.word "<"),cs)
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
  | none => reject "syntax" "unsupported locale lookup token"

def string (s : String) := Lexeme.str (ascii s)

def create (v : Lexeme) : Words :=
  [.word "new",.word "Intl",.dot,.word "Locale",.lp,v,.rp]

def call (method : String) : Words := [.dot,.word method,.lp,.rp]
def compare (a b c : Words) : Words := [.word "assert",.dot,.word "compareArray",.lp] ++
  a ++ [.comma] ++ b ++ [.comma] ++ c ++ [.rp,.semi]
def rootArray : Words := [.lb,string "emoji",.comma,string "eor",.rb]

def direct (r : Request) (method : String) (expected : Words) :=
  compare (create (string r.name) ++ call method) expected [.word (note r.name)]

def init (id : String) (ls : List Request) (trailing : Bool) : Words :=
  [.word "var",.word id,.eq,.lb] ++
  ((ls.map fun t => string t.name).intersperse .comma) ++
  (if trailing then [.comma] else []) ++ [.rb,.semi]

def iterate (id : String) : Words :=
  [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",.word "<",
   .word id,.dot,.word "length",.semi,.word "i",.increment,.rp,.lc,
   .word "var",.word "tag",.eq,.word id,.lb,.word "i",.rb,.semi]

def rootLoop : Words :=
  init "undLocales" und true ++ iterate "undLocales" ++
  [.word "var",.word "locale",.eq] ++ create (.word "tag") ++
  [.semi,.word "assert",.dot,.word "sameValue",.lp,.word "locale",.dot,.word "language",
    .comma,string "und",.comma,.word "tag",.plus,string " must have language subtag 'und'",.rp,.semi] ++
  compare ([.word "locale"] ++ call "getCollations") rootArray
    [string "getCollations() for ",.plus,.word "tag",.plus,string " must return the root collations"] ++
  [.rc] ++ init "privateUseTags" unavailable false ++ iterate "privateUseTags" ++
  compare (create (.word "tag") ++ call "getCollations") rootArray
    [string "getCollations() for unavailable locale ",.plus,.word "tag",.plus,
      string " must return the root collations"] ++ [.rc]

def forLet (x xs : String) : Words :=
  [.word "for",.lp,.word "let",.word x,.word "of",.word xs,.rp,.lc]

def start (p : Program) : Words :=
  [.word "const",.word "locales",.eq,.lb] ++
  p.tests.flatMap (fun t => [string t.input.name,.comma]) ++ [.rb,.semi] ++
  forLet "locale" "locales"

def skip (ctor : String) (method : Words) (test : Lexeme) : Words :=
  [.word "if",.lp,.word "Intl",.dot,.word ctor,.dot,.word "supportedLocalesOf",.lp,
    .word "locale"] ++ method ++ [.rp,.dot,.word "length",test,.number 0,.rp,
    .lc,.word "continue",.semi,.rc]

def letCall (name method : String) : Words :=
  [.word "let",.word name,.eq] ++ create (.word "locale") ++ call method ++ [.semi]

def matrix (lookup : Bool) : Words :=
  skip "NumberFormat" (if lookup then
    [.comma,.lc,.word "localeMatcher",.colon,string "lookup",.rc] else []) (.word ">") ++
  letCall "numberingSystems" "getNumberingSystems" ++
  compare [.word "numberingSystems"] [.lb,string "latn",.rb] [.word localNote] ++ [.rc]

def sortBody : Words := letCall "collations" "getCollations" ++
  [.word "let",.word "sorted",.eq,.word "collations",.dot,.word "slice",.lp,.number 0,.rp] ++
  call "sort" ++ [.semi] ++ compare [.word "collations"] [.word "sorted"] [.word localNote] ++ [.rc]

def resolveBody : Words := skip "Collator" [] .same ++ letCall "collations" "getCollations" ++
  forLet "collation" "collations" ++ [.word "assert",.dot,.word "sameValue",.lp,.word "new",
    .word "Intl",.dot,.word "Collator",.lp,.word "locale",.comma,.lc,.word "collation",.rc,.rp] ++
  call "resolvedOptions" ++ [.dot,.word "collation",.comma,.word "collation",.comma,
    .word localNote,.rp,.semi,.rc,.rc]

def Program.body : Program → Words
  | .longCo => direct long "getCollations" rootArray ++
      direct explicitCo "getCollations" [.lb,string "phonebk",.rb]
  | .longNu => direct long "getNumberingSystems" [.lb,string "latn",.rb] ++
      direct explicitNu "getNumberingSystems" [.lb,string "arab",.rb]
  | .root => rootLoop
  | .byPrefix => start .byPrefix ++ matrix true
  | .byFit => start .byFit ++ matrix false
  | .sorted => start .sorted ++ sortBody
  | .supported => start .supported ++ resolveBody

def parse (ts : Tokens) : Option Program :=
  ([.longCo,.longNu,.root,.byPrefix,.byFit,.sorted,.supported] : List Program).find?
    fun p => (take p.body ts).any List.isEmpty
end JsProof.Test262.IntlLocaleLookup
