import Test262TypedJoinGrowthRead

/-!
Both loops borrow Array.prototype.join using call. Read the same constructor,
initial view and separator hook as for a direct call, ending each assertion at its brace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayJoinGrowth
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed)
open TypedJoin (fold)
open TypedJoinGrowth (Case Shape)
open TypedJoinDetach (initial changed source)
open Resizable (Block)
open TypedArrayResize (format)

abbrev Program := TypedJoinGrowth.Program
abbrev Tokens := Lex.Tokens
def lexAll := TypedJoinGrowth.lexAll

open KeyedTable.Read (take text Reader)
open TypedJoinGrowth.Read (make use view hook returned close)
open TypedCallback.Read (finish)
open IteratorResize.Read (width)

def borrow : TypedCallback.Parts :=
  [.word "Array",.dot,.word "prototype",.dot,.word "join",.dot,.word "call",.lp]

def one (fixed : Bool) : Reader Case := fun t => do
  let (n,t) ← width (← take make t)
  let (m,t) ← width (← take [.comma] t)
  let t ← take ([.rp,.semi] ++ use fixed) t
  let t ← if fixed then take [.comma,.decimal 0,.comma,.decimal n] t else some t
  let (k,t) ← width (← take hook t)
  let (sep,t) ← text (← take returned t)
  let t ← take borrow (← take close t)
  let (expected,t) ← text (← take [.word (view fixed),.comma,.word "evil",.rp,.comma] t)
  return (⟨⟨n,m,k,fixed⟩,sep,expected⟩,← take [.rc] (← finish t))

def parse (t : Tokens) : Option Program := do
  let (f,t) ← one true t
  let (a,[]) ← one false t | none
  return ⟨f,a⟩
end JsProof.Test262.ArrayJoinGrowth
