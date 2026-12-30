import Test262IntlLocaleRangeLex
import Test262IntlLocaleRangeNumbers

/-!
The declaration, iteration binding, option key and diagnostic
interpolation must agree. A valueOf method returning false may appear
at most once. Constant language overrides with and without a second
property use the same option validation semantics as the loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleRange
open Values Objects


open PromiseMethod (take)
open IntlReject.Read (throws endBody)
open Intl.LocaleOptions (Kind)
abbrev Reader (A : Type) := Tokens → Option (A × Tokens)

namespace Read
def which : String → Option OptionKind
  | "invalidLanguageOptions" => some .language
  | "invalidScriptOptions" => some .script
  | "invalidRegionOptions" => some .region
  | "invalidVariantsOptions" => some .variants
  | "invalidCalendarOptions" => some .calendar
  | "invalidCollationOptions" => some .collation
  | "invalidFirstDayOfWeekOptions" => some .weekday
  | "invalidHourCycleOptions" => some .cycle
  | "invalidCaseFirstOptions" => some .casing
  | "invalidNumberingSystemOptions" => some .numbering
  | _ => none

def signed (negative : Bool) : Reader Objects.Value
  | ⟨.word "#big",_⟩::⟨.number n,false⟩::t =>
    some (.primitive (.big (if negative then -(Int.ofNat n) else Int.ofNat n)),t)
  | ⟨.number n,_⟩::t => do
    guard (n ≤ 100000)
    let v := Number.ofNat n
    return (.primitive (.number (if negative then v.negate else v)),t)
  | ⟨.word "Infinity",_⟩::t =>
    some (.primitive (.number (if negative then .negInfinity else .posInfinity)),t)
  | _ => none

def entry : Reader Objects.Value
  | ⟨.str t,_⟩::rest => some (.primitive (.text t),rest)
  | ⟨.tenths 0 5,_⟩::t => some (.primitive (.number half),t)
  | ⟨.minus,_⟩::t => signed true t
  | ⟨.word "Number",_⟩::⟨.dot,_⟩::⟨.word "MIN_VALUE",_⟩::t => some (.primitive (.number minimum),t)
  | ⟨.lc,_⟩::t => do
    let ⟨.word "false",false⟩::t ← take [.word "valueOf",.lp,.rp,.lc,.word "return"] t | none
    return (.object 3,← take [.semi,.rc,.rc] t)
  | t => signed false t

def items : Nat → Reader (List Objects.Value)
  | _,⟨.rb,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,t => do
    let (v,t) ← entry t
    if let ⟨.rb,_⟩::rest := t then return ([v],rest)
    let (xs,t) ← items n (← take [.comma] t)
    return (v::xs,t)

def attempt (tag : String) (t : Tokens) : Option Tokens := do
  take [.word "new",.word "Intl",.dot,.word "Locale",.lp,.str (ascii tag),.comma,.lc]
    (← throws "RangeError" t)

def loop (ts : Tokens) : Option Program := do
  let ⟨.word array,_⟩::t ← take [.word "const"] ts | none
  let k ← which array
  let (xs,t) ← items 48 (← take [.eq,.lb] t)
  guard (xs.countP (fun v => v == .object 3) ≤ 1)
  let name := if k = .collation then "invalidCollationOption" else k.name
  let t ← take [.semi,.word "for",.lp,.word "const",.word name,.word "of",.word array,
    .rp,.lc] t
  let t ← attempt "en" t
  let t ← if k = .collation then take [.word k.name,.colon,.word name,.rc] t
    else take [.word k.name,.rc] t
  let t ← endBody t
  let t ← if k = .collation then some t else take [.comma,.word "#substitution",.word name] t
  let [] ← take [.rp,.semi,.rc] t | none
  return .loop k xs

def language (t : Tokens) : Option (Text × Tokens) := do
  let ⟨.str tag,_⟩::⟨.comma,_⟩::r ← take [.word "language",.colon] (← attempt "nb" t) | none
  return (tag,r)

def done (t : Tokens) := take [.rc,.rp,.semi,.rc,.comma,.word "#plain",.rp,.semi] t

def overrides (t : Tokens) : Option Program := do
  let (a,t) ← language t
  let (b,t) ← language (← done t)
  let ⟨.str r,_⟩::t ← take [.word "region",.colon] t | none
  let [] ← done (← take [.comma] t) | none
  return .overrideTag a b r
end Read

def parse (ts : Tokens) := Read.loop ts <|> Read.overrides ts
end JsProof.Test262.IntlLocaleRange
