import Test262ArrayAtSyntax

/-!
Keep the exact end of every assertion. A count read must have a
corresponding declaration before the receiver literal.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayAt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text number Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (array value)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned)
open ArrayPrepare.Read (small endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId)
open Assignments (ascii)

namespace Read

def series {α : Type} (run : Reader α) : Reader (List α) := fun t => do
  let (first,t) ← run t
  let (more,t) ← ArrayIncludes.Read.several run 14 t
  return (first::more,t)

def calls (t : Tokens) : Option Script := do
  let (hook,t) := match hook t with
    | some (x,u) => (some x,u)
    | none => (none,t)
  let (items,t) ← array (← take [.word "let",.word "a",.eq] t)
  let (tests,t) ← series (check hook.isSome) (← take [.semi] t)
  if t.isEmpty then return .calls hook items tests none
  guard hook.isSome
  let (count,t) ← small (← take (same ++ [.word "valueOfCallCount",.comma]) t)
  let [] ← endAssertion t | none
  return .calls hook items tests (some count)

def nullish (t : Tokens) : Option Script := do
  let (xs,[]) ← series borrowed t | none
  return .borrowed xs

end Read

def parse (t : Tokens) : Option Program := do
  let (kind,t) ← text (← take (same ++ [.word "typeof"] ++ Read.path ++ [.comma]) t)
  let t ← endAssertion t
  return ⟨kind,← Read.calls t <|> Read.nullish t⟩
end JsProof.Test262.ArrayAt
