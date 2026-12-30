import Test262IntlKeywordPreferred

/-!
The supported forms are the two-call toString table, one options-bag
override in each loop iteration, the two-alias matrix and the explicit
keyword preference loops. Diagnostic templates cannot execute arbitrary code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlKeyword
open Values Objects


open Intl.Options (ascii)
open PromiseMethod (take)
namespace Read

def tableName (k : K) : String :=
  match k with
  | .calendar => "validCalendarOptions"
  | .collation => "validCollationOptions"
  | .numbering => "validNumberingSystemOptions"

def previous : K → String
  | .calendar => "en-u-ca-gregory"
  | .collation => "en-u-co-gregory"
  | .numbering => "en-u-nu-latn"

def optionMessage (k : K) (tag : String) :=
  let arg := match k with
    | .calendar => "'" ++ tag ++ "', { calendar: \"${calendar}\" }"
    | .collation => "'" ++ tag ++ "', {collation: \"${collation}\"}"
    | .numbering => "\"" ++ tag ++ "\", { numberingSystem: ${numberingSystem} }"
  template ("new Intl.Locale(" ++ arg ++ ").toString() returns \"${expected}\"")

def compareTag (k : K) (tag : String) : Words :=
  same ++ construct ++ [.str (ascii tag),.comma,.lc,.word k.name,.rc,.rp,
    .dot,.word "toString",.lp,.rp,.comma,.word "expected",.comma,optionMessage k tag,.rp,.semi]

def option (k : K) (ts : Tokens) : Option Program := do
  let (rows,t) ← pairs 11 (← take (declaration (tableName k)) ts)
  let t ← take [.semi,.word "for",.lp,.word "const",.lb,.word k.name,.comma,
    .word "expected",.rb,.word "of",.word (tableName k),.rp,.lc] t
  let [] ← take (compareTag k "en" ++ compareTag k (previous k) ++ [.rc]) t | none
  return .option k (ascii (previous k)) rows

def upper (k : K) (tags : List Text) (ts : Tokens) : Option Program := do
  let (vs,t) ← strings 4 (← take (declaration (collection k)) ts)
  let t ← take ([.semi] ++ each "locale" "locales" ++ each k.name (collection k) ++
    bindName "uppercase" ++ [.word k.name,.dot,.word "toUpperCase",.lp,.rp,.semi]) t
  let msg := template ("new Intl.Locale(\"${locale}\", {" ++ k.name ++ ": \"${uppercase}\"})." ++ k.name)
  let [] ← take (bindName "loc" ++ construct ++ [.word "locale",.comma,.lc,.word k.name,
    .colon,.word "uppercase",.rc,.rp,.semi] ++ same ++ [.word "loc",.dot,.word k.name,
    .comma,.word k.name,.comma,msg,.rp,.semi,.rc,.rc]) t | none
  return .upper k tags vs

def inTag (v : String) : Words :=
  let name := v ++ "InLocale"
  let id := "en-u-${key}-${" ++ v ++ "}"
  let msg := template ("new Intl.Locale(\"" ++ id ++ "\").${option} returns ${canonical}")
  bindName name ++ construct ++ [template id,.rp,.semi] ++ same ++ [.word name,.lb,
    .word "option",.rb,.comma,.word "canonical",.comma,msg,.rp,.semi]

def inOptions (v : String) : Words :=
  let name := v ++ "InOption"
  let msg := template ("new Intl.Locale(\"en\", { ${option}: \"${" ++ v ++ "}\" }).${option} returns ${canonical}")
  bindName name ++ construct ++ [template "en",.comma,.lc,.lb,.word "option",.rb,.colon,
    .word v,.rc,.rp,.semi] ++ same ++ [.word name,.lb,.word "option",.rb,.comma,
    .word "canonical",.comma,msg,.rp,.semi]

def aliases (ts : Tokens) : Option Program := do
  let (xs,t) ← pairs 4 (← take (declaration "keyValueTests" ++ [.lc,.word "key",.colon,
    .str (ascii "ca"),.comma,.word "option",.colon,.str (ascii "calendar"),.comma,
    .word "tests",.colon,.lb]) ts)
  let t ← take [.comma,.rc,.comma,.rb,.semi,.word "for",.lp,.word "const",.lc,
    .word "key",.comma,.word "option",.comma,.word "tests",.rc,.word "of",
    .word "keyValueTests",.rp,.lc,.word "for",.lp,.word "const",.lb,.word "noncanonical",
    .comma,.word "canonical",.rb,.word "of",.word "tests",.rp,.lc] t
  let t ← take (inTag "canonical" ++ inOptions "canonical") t
  let [] ← take (inTag "noncanonical" ++ inOptions "noncanonical" ++ [.rc,.rc]) t | none
  return .aliases xs

def calendar (ts : Tokens) : Option Program := do
  let ⟨.str tag,_⟩::t ← take ([.word "const",.word "loc",.eq] ++ construct) ts | none
  let ⟨.str v,_⟩::t ← take [.comma,.lc,.word "calendar",.colon] t | none
  let ⟨.str s,_⟩::⟨.comma,_⟩::⟨.str _,_⟩::t ← take ([.rc,.rp,.semi] ++ same ++
      [.word "loc",.dot,.word "toString",.lp,.rp,.comma]) t | none
  let ⟨.str x,_⟩::⟨.comma,_⟩::⟨.str _,_⟩::t ← take ([.rp,.semi] ++ same ++
    [.word "loc",.dot,.word "calendar",.comma]) t | none
  let [] ← take [.rp,.semi] t | none
  return .calendar tag v s x

def locales (ts : Tokens) : Option Program := do
  let (tags,t) ← strings 6 (← take (declaration "locales") ts)
  let t ← defaultSemi t
  match t with
  | ⟨.word "const",_⟩::⟨.word "calendars",_⟩::_ => upper .calendar tags t
  | ⟨.word "const",_⟩::⟨.word "numberingSystems",_⟩::_ => upper .numbering tags t
  | ⟨.word "const",_⟩::⟨.word "collations",_⟩::_ => upper .collation tags t
  | _ => empty .collation tags t <|> empty .numbering tags t

end Read

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "var",_⟩::_ => Read.alternatives ts
  | ⟨.word "const",_⟩::⟨.word name,_⟩::_ =>
    match name with
    | "locales" => Read.locales ts
    | "languages" => Read.grid .collation ts <|> Read.grid .numbering ts
    | "loc" => Read.calendar ts
    | "keyValueTests" => Read.aliases ts
    | "validCalendarOptions" => Read.option .calendar ts
    | "validCollationOptions" => Read.option .collation ts
    | "validNumberingSystemOptions" => Read.option .numbering ts
    | _ => none
  | _ => none
end JsProof.Test262.IntlKeyword
