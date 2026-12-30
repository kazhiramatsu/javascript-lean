import Test262IntlCollatorRequestedRead

/-!
Each options-table row supplies its witnesses. Read the two nested
loops including the final assignment to otherValue and the independent
result receivers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorRequested
open Values Objects


open Intl.Options (ascii)
open Intl.CollatorRequested
open Intl.CollatorKeys (Literal)
open IntlNumeral.Read (text rows)
open PromiseMethod (take Reader)
open JsProof.Test262.Runtime (Lexeme)

def literal : Intl.CollatorKeys.Literal → Lexeme
  | .flag b => .word (if b then "true" else "false")
  | .string t => .str t

def record (f : Field) : Words :=
  [.lc,.word "key",.colon,.str (ascii f.axis.tag),.comma,
   .word "property",.colon,.str (ascii f.axis.name),.comma,
   .word "type",.colon,.str (ascii (if f = .numeric then "boolean" else "string")),
   .comma,.word "values",.colon,.lb] ++
    (f.options.map literal).intersperse .comma ++ [.rb,.rc]

def row : Reader Field := fun ts => do
  if let some t := take (record .numeric) ts then return (.numeric,t)
  return (.casing,← take (record .casing) ts)

def prop : Words := [.word "option",.dot,.word "property"]
def assign : Words :=
  [.word "opt",.eq,.lc,.rc,.semi,.word "opt",.lb] ++ prop ++
  [.rb,.eq,.word "value",.semi]

def call (key : Option String) (opt : Bool) : Words :=
  let ext : Words := match key with
    | none => []
    | some k => [.plus,.str (ascii "-u-"),.plus,.word "option",.dot,.word "key",
        .plus,.str (ascii "-"),.plus,.word k]
  [.word "collator",.eq] ++ make ++ [.lb,.word "defaultLocale"] ++ ext ++ [.rb] ++
    (if opt then [.comma,.word "opt"] else []) ++
    [.rp,.semi,.word "result",.eq,.word "collator"] ++ resolved ++ [.lb] ++ prop ++ [.rb,.semi]

def compare (ts : Tokens) : Option Tokens := do
  let (a,t) ← text (← take (assertSame ++ [.word "result",.comma,.word "value",.comma]) ts)
  let (b,t) ← text (← take ([.plus] ++ prop ++ [.plus]) t)
  let (c,t) ← text (← take [.plus,.word "option",.dot,.word "key",.plus] t)
  -- Both interpolated fields are immutable strings from the validated row.
  -- Bound all three fragments before dropping a side-effect-free diagnostic.
  guard (a.length + b.length + c.length ≤ 1024)
  take [.rp,.semi] t

def discover : Words :=
  [.word "option",.dot,.word "values"] ++ startLoop "value" ++ assign ++ call none true ++
  [.word "if",.lp,.word "result",.word "!==",.word "undefined",.both,
   .word "supportedValues",.dot,.word "indexOf",.lp,.word "result",.rp,.same,.minus,
   .number 1,.rp,.lc,.word "supportedValues",.dot,.word "push",.lp,
   .word "result",.rp,.semi,.rc] ++ endLoop

def conflicting : Words :=
  [.word "var",.word "otherValue",.semi,.word "option",.dot,.word "values"] ++
  startLoop "possibleValue" ++
  [.word "if",.lp,.word "possibleValue",.word "!==",.word "value",.rp,.lc,
   .word "otherValue",.eq,.word "possibleValue",.semi,.rc] ++ endLoop ++
  [.word "if",.lp,.word "otherValue",.word "!==",.word "undefined",.rp,.lc] ++
  assign ++ call (some "otherValue") true

def matrix (ts : Tokens) : Option Program := do
  let (fields,t) ← rows row 2 (← take [.word "var",.word "options",.eq,.lb] ts)
  let t ← take ([.semi,.word "options"] ++ startLoop "option" ++
    [.word "var",.word "defaultLocale",.eq,.word "getLocaleBaseName",.lp] ++ defaultTag ++
    [.rp,.semi,.word "var",.word "collator",.comma,.word "opt",.comma,.word "result",.semi,
      .word "var",.word "supportedValues",.eq,.lb,.rb,.semi]) t
  let loop := [.word "supportedValues"] ++ startLoop "value"
  let t ← compare (← take (discover ++ loop ++ call (some "value") false) t)
  let t ← compare (← take (endLoop ++ loop ++ conflicting) t)
  let [] ← take ([.rc] ++ endLoop ++ endLoop) t | none
  return .matrix fields

def parse : Tokens → Option Program
  | ts@(⟨.word "var",_⟩::⟨.word "options",_⟩::_) => matrix ts
  | ts => omitted ts

end JsProof.Test262.IntlCollatorRequested
