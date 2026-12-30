import Test262RegExpFlagEntriesScan
import Test262RegExpFlagEntriesRun

/-! Dense arrays, a single substitution of the current property name
in an optional message, and fixed local iteration variables. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpFlagEntries
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpFlags (Flag)
open RegExpInventory (Target extract Extracted extracted)
open StringFlags (prototype reading)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpIterator (globalId functionPrototype callId)
open PrimitiveHome (key)
open RegExpFlagViews (create Created created initial native argument Arg build proxyName callVia
  typeError fresh)
open RegExpModifier (Source)

def fieldsOnly : List Target → Option (List Flag)
  | [] => some []
  | .field f :: xs => do return f :: (← fieldsOnly xs)
  | _ => none

def plain (c : Char) := c != '$' && (c == ' ' || c == '.' || idPart c)

def template (name raw : String) : Bool := Id.run do
  let '`' :: cs := bytes raw | return false
  let '$' :: '{' :: tail := cs.dropWhile plain | return false
  let (n,'}' :: rest) := ArrayScan.ident tail | return false
  return n == bytes name && rest.dropWhile plain == ['`']

def message (name : String) : Tokens → Option Tokens
  | .rp :: .semi :: .rc :: ts => some ts
  | .comma :: .word msg :: .rp :: .semi :: .rc :: ts =>
    if template name msg then some ts else none
  | _ => none

def initialLoop (names : String) : Reader String
  | .word "for" :: .lp :: .word "var" :: .word item :: .word "of" :: .word xs :: .rp ::
    .lc :: .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "RegExp" ::
    .dot :: .word "prototype" :: .lb :: .word current :: .rb :: .comma ::
    .word "undefined" :: ts => do
    guard (fresh [names] item && names == xs && current == item)
    return (item,← message item ts)
  | _ => none

def indexed (names : String) : Reader String
  | .word "function" :: .word f :: .lp :: .word o :: .comma :: .word a :: .rp :: .lc ::
    .word "for" :: .lp :: .word "var" :: .word i :: .gt :: .decimal 0 :: .semi ::
    .word n :: .word "<" :: .word size :: .dot :: .word "length" :: .semi ::
    .word inc :: .question :: .rp :: .lc :: .word "assert" :: .dot :: .word "sameValue" ::
    .lp :: .word v :: .lb :: .word ps :: .lb :: .word j :: .rb :: .rb ::
    .comma :: .word values :: .lb :: .word k :: .rb :: .rp :: .semi ::
    .rc :: .rc :: ts => do
    guard (fresh [names] o && fresh [names,o] a && fresh [names,o,a] i)
    guard (i == n && i == inc && i == j && i == k && names == size &&
      names == ps && v == o && a == values)
    return (f,ts)
  | _ => none

def borrowedLoop (names : String) : Reader (String × String)
  | .word "function" :: .word f :: .lp :: .word o :: .rp :: .lc ::
    .word "for" :: .lp :: .word "var" :: .word i :: .word "of" ::
    .word xs :: .rp :: .lc :: .word "assert" :: .dot :: .word "throws" :: .lp ::
    .word "TypeError" :: .comma :: .lp :: .rp :: .word "=>" :: .word borrow ::
    .lp :: .word v :: .comma :: .word j :: .rp :: .rp :: .semi :: .rc :: .rc :: ts => do
    guard (fresh [names,borrow] o && fresh [names,o,borrow] i && i == j && xs == names && o == v)
    return ((f,borrow),ts)
  | _ => none

def helper (name : String) : Tokens → Bool
  | [.word "function",.word f,.lp,.word x,.comma,.word y,.rp,.lc,.word "return",.word "Object",
     .dot,.word "getOwnPropertyDescriptor",.lp,.word "RegExp",.dot,.word "prototype",.comma,
     .word k,.rp,.dot,.word "get",.dot,.word "call",.lp,.word self,.rp,.semi,.rc] =>
    f == name && fresh [] x && fresh [x] y && k == y && x == self
  | _ => false

end JsProof.Test262.RegExpFlagEntries
