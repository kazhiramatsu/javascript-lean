import Test262IntlPluralExactRead
import Test262IntlPluralTextRadix

/-!
Read the locale, input, whitespace, base and radix-marker sequences from a full Script. Keep both orders of the same mixed-case radix prefix. Every captured variable, diagnostic label and argument order is bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralText
open Values Objects


open IntlDateFraction (take)
open IntlPluralExact (Words Samples each call baseline assertion pair sampling)
abbrev Tokens := Runtime.Tokens

inductive Form where
  | decimal
  | marked (base : Base) (upper : Bool)
  deriving DecidableEq, Repr, Lean.ToExpr

def Base.letter (upper : Bool) : Base → Char
  | .binary => if upper then 'B' else 'b'
  | .octal => if upper then 'O' else 'o'
  | .hex => if upper then 'X' else 'x'

def forms : List Form :=
  [.decimal,.marked .binary false,.marked .binary true,.marked .octal false,
    .marked .octal true,.marked .hex false,.marked .hex true]

def Form.template (v : String) : Form → String
  | .decimal => "`${" ++ v ++ "}`"
  | .marked b up => "`0" ++ String.singleton (b.letter up) ++ "${" ++ v ++ ".toString(" ++
      toString b.radix ++ ")}`"

def report (location : String) :=
  let tail := if location.isEmpty then "" else ", with " ++ location ++
    " white space U+${ws.codePointAt(0).toString(16).padStart(4, \"0\")}"
  "`${locale}: ${number} as the String \"${n}\" resolves to the same category" ++ tail ++ "`"

def pairReport := "`${locale}: ${start} - ${end} as the Strings \"${n}\" and \"${end}\" resolve to the same category`"

def messages := forms.map (Form.template "number") ++ forms.map (Form.template "start") ++
  ["","leading","trailing","surrounding"].map report ++ [pairReport]

def lexAll (s : String) : Result Tokens :=
  match IntlPluralExact.lex messages (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported plural numeral token"

def representations (v : String) : Words :=
  [.word "for",.lp,.word "let",.word "n",.word "of",.lb] ++
    forms.flatMap (fun f => [.word (f.template v),.comma]) ++ [.rb,.rp,.lc]

def checkSingle (args : Words) (label : String) :=
  assertion (call false args) [.word "expected"] (report label)

def whole := IntlPluralExact.start ++ each "number" "numbers" ++ representations "number" ++
  [.word "let",.word "expected",.eq] ++ call false [.word "number"] ++ [.semi] ++
  checkSingle [.word "n"] "" ++ each "ws" "StrWhiteSpaceChar" ++
  checkSingle [.word "ws",.plus,.word "n"] "leading" ++
  checkSingle [.word "n",.plus,.word "ws"] "trailing" ++
  checkSingle [.word "ws",.plus,.word "n",.plus,.word "ws"] "surrounding" ++ [.rc,.rc,.rc,.rc]

def pairs := IntlPluralExact.start ++ baseline ++ representations "start" ++
  assertion (pair [.word "n"] [.word "String",.lp,.word "end",.rp])
    [.word "expected"] pairReport ++ [.rc,.rc,.rc,.rc]

structure Program where
  samples : Samples
  spaces : Option (List Nat)
  deriving Lean.ToExpr, Repr

def parse (ts : Tokens) : Option Program := do
  let (samples,t) ← sampling ts
  if let some a := take [.word "const",.word "StrWhiteSpaceChar",.eq,.lb] t then
    let (ws,b) ← IntlPluralExact.values (fun | .str [u] => some u | _ => none) 38 a
    let [] ← take whole b | none
    return ⟨samples,some ws⟩
  let [] ← take pairs t | none
  return ⟨samples,none⟩
end JsProof.Test262.IntlPluralText
