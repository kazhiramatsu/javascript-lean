import Test262IntlPreferenceWords

/-!
Read a table of numeric options or an options object with an explicit
undefined. Preserve the three distinct assertions in both cases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPreference
open Values Objects


open Intl.Options (ascii)
open Intl.Preference (Tag)
open PromiseMethod (take)
namespace Read

def numericCall (tag : Tag) (getter := false) :=
  let field := if getter then "numeric equals" else "toString() returns"
  let msg := "new Intl.Locale(\"" ++ tag.input ++ "\", {numeric: ${numeric}})." ++
    field ++ " \"${expected}\""
  comparison tag "numeric" getter msg

def numbers (ts : Tokens) : Option Program := do
  let (xs,t) ← items pair 8 (← take (header "validNumericOptions") ts)
  let t ← take [.semi,.word "for",.lp,.word "const",.lb,.word "numeric",.comma,
    .word "expected",.rb,.word "of",.word "validNumericOptions",.rp,.lc,
    .word "let",.word "expect",.eq,.word "expected",.word "#?",.str (ascii "en-u-kn"),
    .colon,.str (ascii "en-u-kn-false"),.semi] t
  let [] ← take (numericCall .english ++ numericCall .enabled ++ numericCall .lower true ++ [.rc]) t
    | none
  return .booleans xs

def missingStart (tag : Tag) : Words :=
  same ++ construct ++ [.str (ascii tag.input),.comma,.word "options",.rp,.dot]

def note (tag : Tag) :=
  "new Intl.Locale(\"" ++ tag.input ++ "\", {numeric: undefined})."

def missingTag (tag : Tag) (shown : String) (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str s,_⟩::t ← take (missingStart tag ++ [.word "toString",.lp,.rp,.comma]) ts | none
  let msg := note tag ++ "toString() returns \"" ++ shown ++ "\""
  return (s,← take [.comma,.str (ascii msg),.rp,.semi] t)

def missing (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "options",.eq,.lc,.word "numeric",.colon,
    .word "undefined",.rc,.semi] ts
  let (x,t) ← missingTag .english "en" t
  let (y,t) ← missingTag .enabled "en-u-kn" t
  let (b,t) ← boolean (← take (missingStart .lower ++ [.word "numeric",.comma]) t)
  let msg := "The value of " ++ note .lower ++ "numeric equals `false`"
  let [] ← take [.comma,.str (ascii msg),.rp,.semi] t | none
  return .missing x y b

end Read

def parse (data : Tokens) : Option Program :=
  match data with
  | ⟨.word "const",_⟩::⟨.word s,_⟩::_ =>
    match s with
    | "validCaseFirstOptions" => Read.choices .casing data
    | "validHourCycleOptions" => Read.choices .cycle data
    | "validNumericOptions" => Read.numbers data
    | "options" => Read.missing data
    | _ => none
  | _ => none
end JsProof.Test262.IntlPreference
