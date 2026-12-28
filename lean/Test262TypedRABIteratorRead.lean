import Test262IteratorResize

/-!
The iterator is created by a direct typed method on the exact bound view.
The helpers and comparison arrays share the borrowed-call reader.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABIterator
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open KeyedTable.Read (take word Reader)
open IteratorResize (Case Trace Final Fill Image written extent iterator heap owner method run)

abbrev Tokens := Lex.Tokens
abbrev Program := IteratorResize.Program
def lexAll := IteratorResize.lexAll

namespace Read
open IteratorResize.Read (name nat site loop throwing wanted width)

def direct : Reader (IteratorResize.Name × Indexed.Kind) := fun t => do
  let (x,t) ← name t
  let (s,t) ← word (← take [.dot] t)
  let t ← take [.lp,.rp] t
  match s with
  | "entries" => return ((x,.entry),t)
  | "values" => return ((x,.value),t)
  | "keys" => return ((x,.key),t)
  | _ => none

def scenario : Reader Case := fun t => do
  let (s,t) ← site (← take [.word "CreateRabForTest",.lp,.word "ctor",.rp,.semi] (← take loop t))
  let (raises,t) := match take throwing t with
    | some t => (true,t)
    | none => (false,t)
  let ((x,k),t) ← direct (← take [.word "TestIterationAndResize",.lp] t)
  guard (x = s.name)
  let (exp,t) ← wanted raises (← take [.comma] t)
  let (after,t) ← nat (← take [.comma,.word "rab",.comma] t)
  let (size,t) ← width (← take [.comma] t)
  let t ← take [.rp,.semi] t
  let t ← if raises then take [.rc,.rp,.semi] t else some t
  return (⟨s,k,⟨after,size⟩,exp⟩,← take [.rc] t)

def casesFor : Nat → Tokens → Option (List Case)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (c,t) ← scenario t
    return c :: (← casesFor fuel t)

end Read

def parse (ts : Tokens) : Option Program := do
  let all ← Read.casesFor 8 ts
  guard (!all.isEmpty)
  return ⟨all⟩
end JsProof.Test262.TypedRABIterator
