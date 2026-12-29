import Test262TypedRABCopySyntax

/-!
Parse complete loops with optional initialization helper. Each reset
and each assertion stays in program order. Diagnostic expressions are
restricted to the ordinary constructor name plus a string literal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take text)
open IteratorResizeCallback.Read (compare items)

namespace Read

def message (t : Tokens) : Option Tokens := do
  let (_,t) ← text (← take [.comma,.word "ctor",.dot,.word "name",.plus] t)
  take [.rp,.semi] t

def observation (grow : Bool) : Reader Action := fun t => do
  let (q,t) ← invoke false grow t
  let t ← take [.word "ToNumbers",.lp,.word "lengthTracking",.rp,.comma,.lb] (← compare t)
  let (vs,t) ← items 9 t
  return (.returned q vs,← if grow then take [.rp,.semi] t else message t)

def failure : Reader Action := fun t => do
  let (q,t) ← invoke true false (← take IteratorResize.Read.throwing t)
  return (.throws q,← message (← take [.rc] t))

def reset (t : Tokens) : Option Tokens := do
  let (4,t) ← resize t | none
  return t

def fixed : Reader Scenario := fun t => do
  let t ← take [.word "const",.word "fixedLength",.eq,.word "new",.word "ctor",.lp] t
  let t ← take [.word "rab",.comma,.decimal 0,.comma,.decimal 4,.rp,.semi] t
  let ((b,k),t) ← hook false t
  let (a,t) ← failure t
  let (c,t) ← failure (← reset t)
  let (d,t) ← failure (← reset t)
  return (⟨true,false,b,k,[a,.reset,c,.reset,d]⟩,t)

def grow : Reader Scenario := fun t => do
  let t ← take [.word "const",.word "lengthTracking",.eq,.word "new",.word "ctor",
    .lp,.word "rab",.rp,.semi] t
  let ((b,k),t) ← hook true (← linear "lengthTracking" (.decimal 4) t)
  let (a,t) ← observation true t
  let (c,t) ← observation true (← linear "lengthTracking" (.decimal 4) (← reset t))
  return (⟨false,true,b,k,[.assign,a,.reset,.assign,c]⟩,t)

def shrink : Reader Scenario := fun t => do
  let t ← take [.word "const",.word "lengthTracking",.eq,.word "fillWithIndexes",.lp] t
  let t ← take [.word "new",.word "ctor",.lp,.word "rab",.rp,.comma,.decimal 4,.rp,.semi] t
  let ((b,k),t) ← hook false t
  let (a,t) ← observation false t
  return (⟨false,false,b,k,[.assign,a]⟩,t)

def one : Reader Scenario := fun t => do
  let (4,t) ← IteratorSearch.Read.bytesFor "ctors" t | none
  let (s,t) ← fixed t <|> grow t <|> shrink t
  return (s,← take [.rc] t)

def many : Nat → Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    if let some t := helper t then return .helper :: (← many n t)
    let (s,t) ← one t
    return .scenario s :: (← many n t)

end Read

def read (s : String) : Option Piece := do
  let .ok ts := lexAll s | none
  if let some [] := Read.helper ts then return .helper
  let (p,[]) ← Read.one ts | none
  return .scenario p

def casesOf (hasHelper : Bool) : List Piece → Option (List Scenario)
  | [] => some []
  | .helper::_ => none
  | .scenario x::xs => do
    guard (x.growth || x.fixed || hasHelper)
    return x::(← casesOf hasHelper xs)

def grouped : List Piece → Option Program
  | .helper::more => do return ⟨← casesOf true more⟩
  | all => do return ⟨← casesOf false all⟩

def parse (ts : Tokens) : Option Program := (Read.many ts.length ts).bind grouped
end JsProof.Test262.TypedRABCopy
