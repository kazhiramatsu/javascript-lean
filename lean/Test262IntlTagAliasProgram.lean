import Test262IntlTagOrderRead

/-!
Object-entry aliases, optional region synthesis, and two loops over
literal lists of Unicode keys. Both testIntl assertion paths are required.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTagAlias
open Values Objects


open Intl.Options (ascii)
abbrev Tokens := Runtime.Tokens
abbrev Rows := IntlTagOrder.Rows
abbrev lexAll := IntlTagOrder.lexAll

inductive Profile where
  | common | region | zone | yes
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Field where
  | calendar | strength | measure | region | subdivision | zone
  deriving DecidableEq, Repr, Lean.ToExpr

def Field.name : Field → String
  | .calendar => "ca"
  | .strength => "ks"
  | .measure => "ms"
  | .region => "rg"
  | .subdivision => "sd"
  | .zone => "tz"

def Field.size : Field → Nat
  | .calendar | .strength => 2
  | .measure => 1
  | _ => 6

def Field.start (k : Field) := ascii ("und-u-" ++ k.name ++ "-")

inductive Program where
  | table (k : Field) (rows : Rows)
  | yes (aliases others : List Text)
  | digits (invalid valid : List Text)
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.profile : Program → Profile
  | .table .zone _ => .zone
  | .table .region _ | .table .subdivision _ => .region
  | .yes _ _ => .yes
  | _ => .common

namespace Read
open PromiseMethod (take)
abbrev Words := List Runtime.Lexeme
abbrev template := IntlTagOrder.Read.template
abbrev same := IntlTagOrder.Read.same
abbrev call := IntlTagOrder.Read.localeCall

def invoke (v : String) : Words :=
  [.word "isCanonicalizedStructurallyValidLanguageTag",.lp,.word v,.rp]

def diagnostic (v message : String) : Words :=
  [.comma,.str (ascii "\""),.plus,.word v,.plus,.str (ascii ("\" " ++ message)),.rp,.semi]

def wrong (v : String) (shape : Bool) : Words :=
  let message := if shape then "isn't a structurally valid language tag."
    else "isn't a canonical language tag."
  same ++ invoke v ++ [.comma,.word "false"] ++ diagnostic v message

def valid (v : String) (adjective : String := "canonical") : Words :=
  [.word "assert",.lp] ++ invoke v ++ diagnostic v
    ("is a " ++ adjective ++ " and structurally valid language tag.")

def result (v expected : String) : Words :=
  [.word "let",.word "result",.eq] ++ call v ++ [.semi] ++ same ++
  [.word "result",.dot,.word "length",.comma,.number 1,.rp,.semi] ++ same ++
  [.word "result",.lb,.number 0,.rb,.comma,.word expected,.rp,.semi]

def aliases := wrong "tag" false ++ valid "canonical" ++ result "tag" "canonical" ++ [.rc]

def inputs (k : Field) : Words :=
  if k = .subdivision then
    [.word "let",.word "region",.eq,.word "name",.dot,.word "substring",.lp,
      .number 0,.comma,.number 2,.rp,.dot,.word "toUpperCase",.lp,.rp,.semi,
      .word "let",.word "tag",.eq,template "und-${region}-u-sd-${alias}",.semi,
      .word "let",.word "canonical",.eq,template "und-${region}-u-sd-${name}",.semi]
  else
    [.word "let",.word "tag",.eq,.str k.start,.plus,.word "alias",.semi,
      .word "let",.word "canonical",.eq,.str k.start,.plus,.word "name",.semi]

def entries (a b : String) : Words :=
  [.word "for",.lp,.word "let",.lb,.word a,.comma,.word b,.rb,.word "of",
    .word "Object",.dot,.word "entries",.lp,.word "testData",.rp,.rp,.lc]

def table (t : Tokens) : Option Program := do
  let t ← take [.word "const",.word "testData",.eq,.lc] t
  let (xs,t) ← IntlTagOrder.Read.literal 6 t <|> IntlTagOrder.Read.literal 2 t <|>
    IntlTagOrder.Read.literal 1 t
  let t ← take (entries "alias" "name") t
  let choices : List Field := [.calendar,.strength,.measure,.region,.subdivision,.zone]
  let k ← choices.find? (fun k => (take (inputs k) t).isSome)
  let [] ← take (inputs k ++ aliases) t | none
  return .table k xs

end Read
end JsProof.Test262.IntlTagAlias
