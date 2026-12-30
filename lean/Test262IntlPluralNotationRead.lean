import Test262IntlPluralExactRead
import ObjectIntlOptions

/-!
Parse both complete Script shapes. Fixed diagnostic templates are single tokens and only interpolate the current lexical loop variables. Preserve the actual U+00E5 in the malformed option and the line restriction on both callbacks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralNotation
open Values Objects


open Intl.Options (ascii)
open IntlDateFraction (take arrow)
abbrev Tokens := Runtime.Tokens
abbrev Lexeme := Runtime.Lexeme
abbrev Words := List Lexeme

inductive Program where
  | display | options
  deriving Repr, Lean.ToExpr, DecidableEq

namespace Read

def q (value : String) := Runtime.Lexeme.str (ascii value)
def template (t : String) := "`" ++ t ++ "`"

def compact := template "notation (compact, ${compactDisplay})"
def present := template "compactDisplay (compact, ${compactDisplay})"
def omitted := template "compactDisplay not defined for standard notation (undefined, ${compactDisplay})"
def name := template "notation (${notation}, ${compactDisplay})"
def hidden := template "compactDisplay not defined (${notation}, ${compactDisplay})"
def initial := template "notation (compact, undefined)"
def valid := template "Resolved options should have notation ${value}"
def invalid := template "Exception should be thrown for ${value}"
def symbol := template "Exception should be thrown for symbol"

def messages := [compact,present,omitted,name,hidden,initial,valid,invalid,symbol]

def ctor : Words := [.word "new",.word "Intl",.dot,.word "PluralRules",.lp]
def forOf (x : String) : Words := [.word "for",.lp,.word "const",.word x,.word "of"]
def resolve : Words := [.dot,.word "resolvedOptions",.lp,.rp]

def displayOptions (varName r : String) (fields : Words) : Words :=
  [.word "const",.word varName,.eq] ++ ctor ++
    (if fields.isEmpty then [] else [.word "undefined",.comma,.lc] ++ fields ++ [.rc]) ++
    [.rp,.semi,.word "const",.word r,.eq,.word varName] ++ resolve ++ [.semi]

def same (r key : String) (expected diagnostic : Lexeme) : Words :=
  [.word "assert",.dot,.word "sameValue",.lp,.word r,.dot,.word key,.comma,
    expected,.comma,diagnostic,.rp,.semi]

def miss (r : String) (diagnostic : Lexeme) : Words :=
  [.word "assert",.lp,.bang,.lp,q "compactDisplay",.word "in",.word r,.rp,.comma,diagnostic,.rp,.semi]

def longShort : Words := [.lb,q "long",.comma,q "short"]
def explicitCompact : Words := [.word "notation",.colon,q "compact"]
def implicitNote (r : String) :=
  same r "notation" (q "standard") (q "notation (standard is the default)")

def displayRows : Words :=
  forOf "compactDisplay" ++ longShort ++ [.rb,.rp,.lc] ++
  displayOptions "compact" "compactResolved" (explicitCompact ++ [.comma,.word "compactDisplay"]) ++
  same "compactResolved" "notation" (q "compact") (.word compact) ++
  same "compactResolved" "compactDisplay" (.word "compactDisplay") (.word present) ++
  displayOptions "undefinedNotation" "undefinedResolved" [.word "compactDisplay"] ++
  implicitNote "undefinedResolved" ++ miss "undefinedResolved" (.word omitted) ++ [.rc]

def standardRows : Words :=
  forOf "notation" ++ [.lb,q "standard",.comma,q "scientific",.comma,q "engineering",.rb,.rp,.lc] ++
  forOf "compactDisplay" ++ longShort ++ [.comma,.word "undefined",.rb,.rp,.lc] ++
  displayOptions "pr" "resolved" [.word "notation",.comma,.word "compactDisplay"] ++
  same "resolved" "notation" (.word "notation") (.word name) ++
  miss "resolved" (.word hidden) ++ [.rc,.rc]

def noLabels : Words :=
  displayOptions "compactUndefined" "compactUndefinedResolved" explicitCompact ++
  same "compactUndefinedResolved" "notation" (q "compact") (.word initial) ++
  same "compactUndefinedResolved" "compactDisplay" (q "short") (q "compactDisplay (short is the default)") ++
  displayOptions "allUndefined" "allUndefinedResolved" [] ++ implicitNote "allUndefinedResolved" ++
  miss "allUndefinedResolved" (q "compactDisplay not defined for standard notation")

def vectors : Words :=
  [.word "const",.word "validValues",.eq,.lb,q "standard",.comma,q "compact",.comma,
    q "scientific",.comma,q "engineering",.rb,.semi,.word "const",.word "invalidValues",.eq,
    .lb,q "COMPACT",.comma,.str [115,116,229,110,100,97,114,100],.comma,.number 123,.comma,
    .word "false",.comma,.word "null",.comma,.lc,.rc,.comma,.lb,.rb,.comma,q "",.rb,.semi]

def called (v : Words) : Words :=
  ctor ++ [q "en",.comma,.lc,.word "notation",.colon] ++ v ++ [.rc,.rp,.semi]

def accept (boxed : Bool) : Words :=
  forOf "value" ++ [.word "validValues",.rp,.lc,.word "const",.word "pr",.eq] ++
  called (if boxed then [.word "new",.word "String",.lp,.word "value",.rp] else [.word "value"]) ++
  [.word "assert",.lp,.word "pr"] ++ resolve ++
  [.dot,.word "notation",.same,.word "value",.comma,.word valid,.rp,.semi,.rc]

def denied (error : String) : Words :=
  [.word "assert",.dot,.word "throws",.lp,.word error,.comma,.lp,.rp]

def denialBody (v : Words) (label : String) : Words :=
  [.lc] ++ called v ++ [.rc,.comma,.word label,.rp,.semi]

def options (ts : Tokens) : Option Program := do
  let t ← take vectors ts
  let t ← take (accept false ++ accept true) t
  let t ← take (forOf "value" ++ [.word "invalidValues",.rp,.lc] ++ denied "RangeError") t
  let t ← take (denialBody [.word "value"] invalid ++ [.rc] ++ denied "TypeError") (← arrow t)
  let [] ← take (denialBody [.word "Symbol",.lp,q "foo",.rp] symbol) (← arrow t) | none
  return .options
end Read

def lexAll (s : String) : Result Tokens :=
  match IntlPluralExact.lex Read.messages (s.utf8ByteSize+1) false (bytes s) with
  | some xs => .ok xs
  | none => reject "syntax" "unsupported notation option token"

def parse (ts : Tokens) : Option Program := do
  match ts with
  | ⟨.word "for",_⟩::_ =>
    let t ← take Read.displayRows ts
    let t ← take Read.standardRows t
    let [] ← take Read.noLabels t | none
    return .display
  | _ => Read.options ts
end JsProof.Test262.IntlPluralNotation
