import Test262IntlRegionCandidates

/-!
Read both passes of the region-priority suites. Distinguishing
an adjacent pair is a prerequisite to testing the derived route.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRegion
open Values Objects


open Intl.Region
open PromiseMethod (take sameLine)

namespace Read
def adjacent (field : String) (higher : Bool) (s : ServicePart) : Words :=
  let i : Words := if higher then [] else [.plus,.number 1]
  constant field ++ newLocale ++ [.word "levels",.lb,.word "i"] ++ i ++
    [.rb,.dot,.word "region",.rp] ++ call s ++ [.semi]

def distinguish (s : ServicePart) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "let",.word "i",.eq,.number 0,.semi,.word "i",
    .word "<",.word "levels",.dot,.word "length",.minus,.number 1,.semi,.word "i"] ts
  guard (sameLine t)
  let t ← take [.increment,.rp,.lc] t
  let t ← take (adjacent "higher" true s) t
  let t ← take (adjacent "lower" false s) t
  let (_,t) ← text (← take [.word "assert",.lp,.bang,.word (testName s),.lp,
    .word "higher",.comma,.word "lower",.rp,.comma,.word "#adjacent",.plus] t)
  take [.rp,.semi,.rc] t

def invoke (x : String) (s : ServicePart) :=
  newLocale ++ [.word x,.rp] ++ call s

def assertions (s : ServicePart) : Words :=
  let left := invoke "locale" s
  let right := invoke "region" s
  if s = .week then
    constant "weekInfo" ++ left ++ [.semi] ++ constant "expected" ++ right ++
      [.semi] ++ weekCheck "expected" "#levels"
  else
    [.word "assert",.dot,.word "compareArray",.lp] ++ left ++ [.comma] ++ right ++
      [.comma,.word "#levels",.rp,.semi]

def levels (s : ServicePart) (ts : Tokens) : Option Program := do
  let (ps,t) ← array level (← take (constant "levels") ts)
  let t ← equality s (← take [.semi] t)
  let t ← distinguish s t
  let t ← take [.word "for",.lp,.word "const",.lc,.word "description",.comma,
    .word "locale",.comma,.word "region",.rc,.word "of",.word "levels",.rp,.lc] t
  let [] ← take (assertions s ++ [.rc]) t | none
  return .levels s ps

def contrasting (v name : String) :=
  constant v ++ [.bang,.word "compareArray",.lp,.word name] ++ call .hours ++
    [.comma,.word "hourCycles",.rp,.semi]

def contrasts (ts : Tokens) : Option Program := do
  let (cs,t) ← array compareEntry (← take (constant "candidates") ts)
  let t ← take [.semi,.word "let",.word "found",.eq,.word "false",.semi,
    .word "for",.lp,.word "const",.lc,.word "region",.comma,.word "languages",.colon,
    .lb,.word "lang1",.comma,.word "lang2",.rb,.rc,.word "of",.word "candidates",.rp,.lc] t
  let t ← take (constant "control" ++ newLocale ++ [.word "#control",.rp,.semi] ++
    constant "hourCycles" ++ [.word "control"] ++ call .hours ++ [.semi]) t
  let t ← take (constant "locale1" ++ newLocale ++ [.word "#first",.rp,.semi] ++
    constant "locale2" ++ newLocale ++ [.word "#second",.rp,.semi]) t
  let t ← take (contrasting "lang1Different" "locale1" ++
    contrasting "lang2Different" "locale2") t
  let (_,t) ← text (← take [.word "if",.lp,.word "lang1Different",.word "||",
    .word "lang2Different",.rp,.lc,.word "found",.eq,.word "true",.semi,
    .word "break",.semi,.rc,.rc,.word "assert",.lp,.word "found",.comma] t)
  let [] ← take [.rp,.semi] t | none
  return .contrasts cs

end Read

def parse (ts : Tokens) : Option Program := do
  let s ← Read.api ts
  match ts with
  | ⟨.word "const",_⟩::⟨.word "levels",_⟩::_ => Read.levels s ts
  | ⟨.word "const",_⟩::⟨.word "candidates",_⟩::_ => Read.contrasts ts
  | _ => Read.find s ts
end JsProof.Test262.IntlRegion
