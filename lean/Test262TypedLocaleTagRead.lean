import Test262TypedLocaleFormatRead

/-!
A locale hook returns an object. Distinguish an own callable toString
with a throwing fallback from a non-callable toString with a callable
valueOf. A third variant saves this in an array for a later comparison.
A separate frontend requires the matching compareArray helper.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleTag
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open TypedArrays.Locale (Ran)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Lookup)
open TypedArrayBrands (Entry resolve)
open Conversion (toStringKey valueOfKey)
open TypedJoin (ReadFrom)

open TypedArrays.Locale (formed from_pieces)
open ArrayJoin (Picks render)
open TypedLocale (Site Hook Memory piece ops initial present)
open TypedLocaleFormat.Literal (tag1 tag2 ReadsSeparator MakesTags)
open TypedLocaleFormat.Read (separator)
open TypedLocale.Read (method hook variableArray build sample reset)
abbrev Tokens := Lex.Tokens
def lexAll := TypedLocale.lexAll

structure Program where
  input : Input
  site : Site
  expected : List Text
  count : Nat
  deriving Repr, Lean.ToExpr

def Program.hook (p : Program) : Hook := ⟨p.input.family,p.site,.tag⟩

namespace Read

def start : Parts := [.word "var",.word "calls",.semi]
def push : Parts := [.word "calls",.dot,.word "push",.lp,.word "this",.rp,.semi]
def returns : Parts := [.word "return",.str (ascii "hacks"),.plus,.word "calls"]
def unused : Parts := [.comma,.word "valueOf",.colon] ++ simple ++
  [.word "throw",.word "new",.word "Test262Error",.lp]

def body (site : Site) (t : Tokens) : Option Tokens := do
  if site = .direct then
    return ← take (push ++ returns ++ [.dot,.word "length",.semi,.rc,.semi]) t
  let t ← take (returns ++ [.semi,.rc]) (← increment "calls" t)
  if site = .text then
    let (_,t) ← text (← take unused t)
    return ← take [.rp,.semi,.rc,.rc,.semi,.rc,.semi] t
  take [.rc,.semi,.rc,.semi] t

def labels : Reader (List Text) := fun t => do
  let (x,t) ← text (← take (binding "expected" ++ [.lb]) t)
  let (y,t) ← text (← take [.comma] t)
  let t ← take [.rb,.dot,.word "join",.lp,.word "separator",.rp,.semi] t
  return ([x,y],t)

def copied : Parts :=
  [.word "assert",.lp,.word "compareArray",.lp,.word "new",.word "TA",.lp,.word "calls",
    .rp,.comma,.word "sample",.rp]

def claims (direct : Bool) : Reader Nat := fun t => do
  let t ← if direct then take [.word "calls",.eq,.lb,.rb,.semi] t else take reset t
  let t ← finish (← take (same ++ sample ++ [.comma,.word "expected"]) t)
  if direct then return (2,← finish (← take copied t))
  let (n,t) ← nat (← take (same ++ [.word "calls",.comma]) t)
  return (n,← finish t)

def program (direct : Bool) (t : Tokens) : Option Program := do
  let (f,t) ← method (← take (separator ++ start) t)
  let (site,t) ← hook t
  guard (decide (site = .direct) = direct)
  let (arr,t) ← variableArray f (← body site t)
  let (tags,t) ← labels t
  let (family,t) ← TypedCallback.Read.family t
  guard (family = f)
  let (xs,t) ← build f arr t
  let (count,t) ← claims direct t
  let [] ← TypedSpecies.Read.endAll t | none
  return ⟨⟨f,xs⟩,site,tags,count⟩

end Read

def parse := Read.program false
end JsProof.Test262.TypedLocaleTag
