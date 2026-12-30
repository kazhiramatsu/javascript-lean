import Test262IntlRegionRead

/-!
Match the candidate loop from its receiver through its first
return, with explicit lexical checks at restricted productions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRegion
open Values Objects


open Intl.Region
open PromiseMethod (take sameLine)

namespace Read
abbrev Kind := Intl.Region.Source
abbrev Words := List Runtime.Lexeme

def which : Tokens → Option Kind
  | [] => none
  | ⟨.word "candidate",_⟩::_ | ⟨.word "regionTag",_⟩::_ => some .likelyRegion
  | ⟨.word "overrideTag",_⟩::_ => some .overrideRegion
  | ⟨.word "subdivisionTag",_⟩::_ => some .subdivision
  | _::ts => which ts

def binding : Kind → String
  | .likelyRegion => "language"
  | .overrideRegion => "overrideTag"
  | .subdivision => "subdivisionTag"

def result : ServicePart → String
  | .calendar => "expectedCalendars"
  | .hours => "expectedHourCycles"
  | .week => "expectedWeekInfo"

def valueId (s : ServicePart) (k : Kind) :=
  let name := match s with
    | .calendar => "calendars"
    | .hours => "hourCycles"
    | .week => "weekInfo"
  name ++ match k with
    | .likelyRegion => "WithLikelyRegion"
    | .overrideRegion => "WithOverrideRegion"
    | .subdivision => "WithSubdivisionRegion"

def refTag (s : ServicePart) (k : Kind) : Words :=
  match k with
  | .likelyRegion =>
    if s = .week then [.word "regionTag"] else [.word "candidate"]
  | _ => [.lb,.word (binding k),.comma,.word "regionTag",.rb]

def baseline (s : ServicePart) (k : Kind) :=
  if k = .overrideRegion then
    if s = .week then "baseLocale" else "withoutOverride"
  else "fallbackLocale"

def compareSide (s : ServicePart) (k : Kind) : Words :=
  if k = .likelyRegion ∧ s ≠ .week then
    constant "locale" ++ newLocale ++ [.word "candidate",.rp,.semi] ++
      constant (valueId s k) ++ [.word "locale"] ++ call s ++ [.semi]
  else
    constant (valueId s k) ++ newLocale ++ [.word "regionTag",.rp] ++ call s ++ [.semi]

def replace (key patternId : String) : Words :=
  [.word key,.dot,.word "replace",.lp,.word patternId,.comma,.str [],.rp,.semi]

def otherSide (s : ServicePart) (k : Kind) : Words :=
  let make := constant (baseline s k) ++ newLocale
  let sub := k = .subdivision
  let maximize : Words :=
    if sub then [.dot,.word "maximize",.lp,.rp,.semi] else [.semi]
  match k with
  | .likelyRegion =>
    let prefix0 : Words := if s = .week then replace "regionTag" "#region"
      else [.word "locale",.dot,.word "language",.semi]
    constant "bareLanguage" ++ prefix0 ++ make ++ [.word "#world",.rp,.semi]
  | _ =>
    if s = .week then
      constant "baseName" ++ replace (binding k) "#extension" ++ make ++
        [.word "baseName",.rp] ++ maximize
    else
      let bare := newLocale ++ [.word (binding k),.rp,.dot,.word "baseName"]
      if sub then
        constant "bareLanguage" ++ bare ++ [.semi] ++ make ++
          [.word "bareLanguage",.rp] ++ maximize
      else make ++ bare ++ [.rp,.semi]

def loop (s : ServicePart) (k : Kind) (ts : Tokens) : Option Tokens := do
  let t ← take ([.semi,.word "for",.lp,.word "const"] ++ refTag s k ++
    [.word "of",.word "candidates",.rp,.lc]) ts
  let t ← take (compareSide s k) t
  let t ← take (otherSide s k) t
  let t ← take ([.word "if",.lp,.bang,.word (testName s),.lp,.word (baseline s k)] ++
    call s ++ [.comma,.word (valueId s k),.rp,.rp,.lc,.word "return"]) t
  guard (sameLine t)
  let arg := if k = .likelyRegion then "bareLanguage" else binding k
  let (_,t) ← text (← take [.lb,.word arg,.comma,.word (valueId s k),.rb,.semi,
    .rc,.rc,.word "assert",.lp,.word "false",.comma] t)
  take [.rp,.semi,.rc] t

def weekCheck (rhs msg : String) : Words :=
  [.word "assert",.dot,.word "sameValue",.lp,.word "weekInfo",.dot,.word "firstDay",
    .comma,.word rhs,.dot,.word "firstDay",.comma,.word msg,.rp,.semi,
    .word "assert",.dot,.word "compareArray",.lp,.word "weekInfo",.dot,.word "weekend",
    .comma,.word rhs,.dot,.word "weekend",.comma,.word msg,.rp,.semi]

def check (s : ServicePart) (k : Kind) : Words :=
  let msg := "#" ++ binding k
  if s = .week then
    constant "weekInfo" ++ [.word "locale"] ++ call s ++ [.semi] ++ weekCheck (result s) msg
  else
    [.word "assert",.dot,.word "compareArray",.lp,.word "locale"] ++ call s ++
      [.comma,.word (result s),.comma,.word msg,.rp,.semi]

def find (s : ServicePart) (ts : Tokens) : Option Program := do
  let t ← equality s ts
  let t ← take [.word "function",.word "findSuitableTestData",.lp,.rp,.lc,
    .word "const",.word "candidates",.eq] t
  let k ← which t
  let (cs,t) ← array (if k = .likelyRegion then likely s else tags s k) t
  let t ← loop s k t
  let t ← take ([.word "const",.lb,.word (binding k),.comma,.word (result s),.rb,
    .eq,.word "findSuitableTestData",.lp,.rp,.semi] ++ constant "locale" ++
    newLocale ++ [.word (binding k),.rp,.semi]) t
  let [] ← take (check s k) t | none
  return .find s k cs

end Read
end JsProof.Test262.IntlRegion
