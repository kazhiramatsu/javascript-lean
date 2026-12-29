import Test262TypedLocaleFormatNative

/-!
Read the prototype descriptors and selected factory filter, or the
ordinary separator computation, three explicit indexed calls and
left-associated concatenation. Reject changed indices and unchecked tails.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleFormat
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
abbrev Tokens := Lex.Tokens
def lexAll := TypedLocale.lexAll

structure Program where
  input : Input
  getter : Option Nat
  deriving Repr, Lean.ToExpr

namespace Read

def separator : Parts :=
  binding "separator" ++ [.lb,.str [],.comma,.str [],.rb] ++ TypedLocale.Read.locale ++ [.semi]

def term (i : Nat) : Parts :=
  [.word "sample",.lb,.decimal i,.rb] ++ TypedLocale.Read.locale ++
    [.dot,.word "toString",.lp,.rp]

def plus : Parts := [.plus,.word "separator",.plus]

def comparison (f : Family) (t : Tokens) : Option Program := do
  let (arr,t) ← TypedLocale.Read.variableArray f (← take separator t)
  let (family,t) ← TypedCallback.Read.family t
  guard (family = f)
  let (xs,t) ← TypedLocale.Read.build f arr t
  let t ← take (binding "expected" ++ term 0 ++ plus ++ term 1 ++ plus ++ term 2 ++ [.semi]) t
  let t ← take (same ++ TypedLocale.Read.sample ++ [.comma,.word "expected"]) t
  let [] ← TypedSpecies.Read.endAll (← finish t) | none
  return ⟨⟨f,xs⟩,none⟩

def internal (t : Tokens) : Option Program := do
  let (input,t) ← TypedSpecies.Read.input (← TypedCallbackLength.Read.prologue t)
  let t ← take (TypedInternal.Read.install ++ TypedLocale.Read.sample ++ [.semi]) t
  let (counter,t) ← TypedInternal.Read.counter t
  let [] ← take TypedCallbackLength.Read.fixedFactory t | none
  return ⟨input,some counter⟩

end Read

def parse (t : Tokens) :=
  Read.internal t <|> Read.comparison .numeric t <|> Read.comparison .big t
end JsProof.Test262.TypedLocaleFormat
