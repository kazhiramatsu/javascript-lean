import Test262KeyedShapeSyntax

/-!
Read only unmodified intrinsic paths. A call without new must still have
a real argument list. The local binding in the failing new-expression
is checked independently of the symbol and the prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Initial)
open GeneratorMeta (Probe)

namespace Read
open KeyedTable.Read (Reader take kind word label)

def prototype (b : Brand) (t : Tokens) :=
  take [.word b.label,.dot,.word "prototype"] t

def iterator (t : Tokens) :=
  take [.lb,.word "Symbol",.dot,.word "iterator",.rb] t

def aliasOf (t : Tokens) : Option Program := do
  let (b,t) ← strong (← same t)
  let t ← iterator (← take [.dot,.word "prototype"] t)
  let (method,t) ← word (← take [.dot] (← prototype b (← take [.comma] t)))
  guard (["keys","values","entries"].contains method)
  let t ← take [.word "verifyProperty",.lp] (← take [.semi] (← label t))
  let t ← take [.comma,.word "Symbol",.dot,.word "iterator"] (← prototype b t)
  return .aliasOf b method (← probe t)

def args : Reader Initial := fun t => do
  let t ← take [.lp] t
  if let some t := take [.rp] t then return (.omit,t)
  if let some t := take [.word "null",.rp] t then return (.nullish .null,t)
  return (.array [],← take [.lb,.rb,.rp] t)

def direct : Reader (Brand × Initial) := fun t => do
  let (b,t) ← kind (← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
    .comma,.word "function",.lp,.rp,.lc] t)
  let (arg,t) ← args t
  return ((b,arg),← take [.semi] (← label (← take [.semi,.rc] t)))

def omitted (t : Tokens) : Option Program := do
  let ((b,x),t) ← direct t
  let ((c,y),[]) ← direct t | none
  guard (decide (b = c))
  return .direct b x y

def test (t : Tokens) : Option Program := do
  let (b,t) ← kind (← take [.word "isConstructor",.lp] (← same t))
  let iter := do iterator (← take [.dot,.word "prototype"] t)
  let (d,t) ← boolean (← take [.rp,.comma] (iter.getD t))
  let t ← take [.semi] (← label t)
  if iter.isNone then
    let (a,t) ← args (← take [.word "new",.word b.label] t)
    let [] ← take [.semi] t | none
    return .constructor b d a
  guard (!b.weak)
  let (x,t) ← word (← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
    .comma,.lp,.rp,.arrow,.lc,.word "let"] t)
  guard (x == "m" || x == "s")
  let (arg,t) ← args (← take [.eq,.word "new",.word b.label] t)
  let t ← iterator (← take [.semi,.word "new",.word x] t)
  let [] ← take [.lp,.rp,.semi,.rc,.rp,.semi] t | none
  return .standard b d arg

end Read

def parse (t : Tokens) : Option Program :=
  Read.descriptor t <|> Read.callThis t <|> Read.aliasOf t <|> Read.omitted t <|> Read.test t
end JsProof.Test262.KeyedShape
