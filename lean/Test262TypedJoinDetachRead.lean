import Test262TypedJoin

/-!
The separator method must detach this sample's buffer before returning
its literal string. The helper explicitly excludes immutable factories.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinDetach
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
open TypedArrays.Join (Joined)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Sequence sequence)
open TypedArraySetup (Detached)
open TypedJoin (ReadFrom fold)
open TypedRange (Lookup)

abbrev Tokens := Lex.Tokens
def lexAll := TypedWindow.lexAll

structure Program where
  input : Input
  separator : Text
  expected : Text
  deriving Repr, Lean.ToExpr

namespace Read

def sample : Parts := [.word "const",.word "sample",.eq]

def hook : Parts :=
  [.word "const",.word "separator",.eq,.lc,.word "toString",.lp,.rp,.lc,
   .word "$DETACHBUFFER",.lp,.word "sample",.dot,.word "buffer",.rp,.semi,.word "return"]

def confirm : Parts :=
  [.semi,.rc,.rc,.semi] ++ same ++ TypedJoin.Read.join ++ [.word "separator",.rp,.comma]

end Read

def parse (t : Tokens) : Option Program := do
  let (k,t) ← TypedCallback.Read.family t
  let (xs,t) ← TypedCallback.Read.create k (← take Read.sample t)
  let (separator,t) ← text (← take ([.semi] ++ Read.hook) t)
  let (expected,t) ← text (← take Read.confirm t)
  let [] ← take TypedSetGate.Read.endOf (← finish t) | none
  return ⟨⟨k,xs⟩,separator,expected⟩
end JsProof.Test262.TypedJoinDetach
