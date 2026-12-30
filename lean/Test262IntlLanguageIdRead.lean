import Test262IntlLanguageIdDirect

/-!
Check each loop, update of the expected string, and assertion expression.
The common source scanner handles contiguous ||, ? and literal templates.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLanguageId
open Values Objects


open Intl.Options (ascii)
open PromiseMethod (take)
namespace Read

def languages (ts : Tokens) : Option Program := do
  let name := "validLanguageOptions"
  let ([x],t) ← array pair 1 (← take (header name) ts) | none
  let t ← take (loop name "language" ++ [.word "let"] ++ assign ++ orDefault "en" ++ [.semi]) t
  let t ← take (report "language" "en" ++ assign ++ [.lp] ++ orDefault "en" ++
    [.rp,.plus,.str (ascii "-US"),.semi] ++ report "language" "en-US" ++ thrown "en-els" ++ [.rc]) t
  let label := "invalidLanguageOptions"
  let (xs,t) ← array operand 4 (← take (header label) t)
  let t ← take [.word "for",.lp,.word "const",.word "language",.word "of",.word label,.rp,.lc] t
  let [] ← take (thrown "en" ++ thrown "en-US" ++ thrown "en-els" ++ [.rc]) t | none
  return .languages x xs

def regionTrial (tag : String) (added : Bool) : Words :=
  let body := if added then [.lp] ++ orDefault tag ++ [.rp,.plus,.str (ascii "-u-ca-gregory")]
    else orDefault tag
  assign ++ body ++ [.semi] ++ report "region" (tag ++ if added then "-u-ca-gregory" else "")

def regions (ts : Tokens) : Option Program := do
  let name := "validRegionOptions"
  let (xs,t) ← array pair 4 (← take (header name) ts)
  let t ← take (loop name "region" ++ [.word "let",.word "options",.eq,.lc,.word "region",.rc,
    .semi,.word "let"]) t
  let [] ← take (regionTrial "en" false ++ regionTrial "en-US" false ++ regionTrial "en" true ++
    regionTrial "en-US" true ++ [.rc]) t | none
  return .regions xs

def tested (otherwise : String) (paren : Bool) : Words :=
  let yes : Words := [.str (ascii "en-"),.plus,.word "expected"]
  [.word "expected",.word "#?"] ++ (if paren then .lp::yes ++ [.rp] else yes)
    ++ [.colon,.str (ascii otherwise)]

def scripts (ts : Tokens) : Option Program := do
  let name := "validScriptOptions"
  let (xs,t) ← array pair 5 (← take (header name) ts)
  let t ← take (loop name "script" ++ [.word "let"] ++ assign ++ tested "en" false ++ [.semi]) t
  let t ← take (report "script" "en" ++ assign ++ [.lp] ++ tested "en" true ++
    [.rp,.plus,.str (ascii "-DK"),.semi]) t
  let [] ← take (report "script" "en-DK" ++ assign ++ tested "en-Cyrl" true ++
    [.semi] ++ report "script" "en-Cyrl" ++ [.rc]) t | none
  return .scripts xs

end Read

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "const",_⟩::⟨.word "validLanguageOptions",_⟩::_ => Read.languages ts
  | ⟨.word "const",_⟩::⟨.word "validRegionOptions",_⟩::_ => Read.regions ts
  | ⟨.word "const",_⟩::⟨.word "validScriptOptions",_⟩::_ => Read.scripts ts
  | ⟨.word "assert",_⟩::_ => Read.twice ts <|> Read.languageUnset ts <|> Read.scriptUnset ts
  | _ => none
end JsProof.Test262.IntlLanguageId
