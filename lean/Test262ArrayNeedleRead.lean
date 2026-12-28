import Test262ArrayNeedleSyntax

/-!
New Array evaluates its arguments in order. Each indexed assignment
and each comparison is bound independently. The only optional final
semicolon here occurs at end of input.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayNeedle
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum number Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal wrappers)
open IteratorCells.Read (binding value)
open IteratorCells.Id (root source control expected arrayProto arrayCtor objectCtor)
open Assign (lengthKey indexKey)
open ArrayThis (checkedField checked_get)
open ArrayThis.Read (returned)
open ArrayDelete.Read (location)
open ArraySearch (Method Request)
open ArraySearch.Gap (Replayed Accounted)
open ArrayHost (methodName methodRef ops plain_ops)
open ArrayZero (arrayText joinId intrinsic)
open Compound.ArithmeticNumber (quotient)

namespace Read

def args (c : Context) : Nat → Reader (List Operand)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rp] t then return ([],t)
    let (v,t) ← operand c t
    if let some t := take [.rp] t then return ([v],t)
    let (xs,t) ← args c n (← take [.comma] t)
    return (v::xs,t)

def edits (c : Context) : Nat → Reader (List (Nat × Operand))
  | 0,_ => none
  | n+1,t => do
    let some (i,t) := location "a" t | return ([],t)
    let (v,t) ← operand c (← take [.eq] t)
    let (xs,t) ← edits c n (← take [.semi] t)
    return ((i,v)::xs,t)

def offset : Reader (Option Number) := fun t => do
  let some t := take [.comma] t | return (none,t)
  let (n,t) ← number t
  return (some n,t)

def check (c : Context) : Reader Check := fun t => do
  let (m,t) ← ArrayHost.Read.method (← take (same ++ [.word "a",.dot]) t)
  let (needle,t) ← operand c (← take [.lp] t)
  let (index,t) ← offset t
  let (d,t) ← value (← take [.rp,.comma] t)
  return (⟨m,needle,index,none,d⟩,← endAssertion t)

def checks (c : Context) : Nat → Tokens → Option (List Check)
  | 0,_ => none
  | n+1,t => do
    let (q,t) ← check c t
    if t.isEmpty then return [q]
    return q::(← checks c n t)

def named (t : Tokens) : Option Program := do
  let (ctx,t) ← context t
  let (xs,t) ← args ctx 24 (← take (newArray "a") t)
  let (ys,t) ← edits ctx 16 (← take [.semi] t)
  return ⟨.construct ctx xs ys,← checks ctx 16 t⟩

def reciprocal (t : Tokens) : Option Program := do
  let (numerator,t) ← number (← take same t)
  let (item,t) ← value (← take [.word "/",.lb] t)
  let (m,t) ← ArrayHost.Read.method (← take [.rb,.dot] t)
  let (needle,t) ← value (← take [.lp] t)
  let (index,t) ← offset t
  let (want,t) ← value (← take [.rp,.comma] t)
  let t ← take [.rp] t
  let [] := (take [.semi] t).getD t | none
  return ⟨.literal item,[⟨m,.atom needle,index,some numerator,want⟩]⟩

end Read

def parse (t : Tokens) := Read.named t <|> Read.reciprocal t
end JsProof.Test262.ArrayNeedle
