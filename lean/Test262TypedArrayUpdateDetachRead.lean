import Test262TypedArrayUpdateDetachRun

/-! Source bindings before an explicit detach. The global descriptor
option is restricted to a complete pure literal. A local descriptor
option must read the current sample before detachment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000

namespace JsProof.Test262.TypedArrayUpdateDetach

abbrev lexAll := TypedArrayResizeScan.lexAll

namespace Parser
open Objects
open Objects.Properties (Fields)
open TypedArrayFamily (Family)
open TypedArrayBrands (Reader Tokens)
open TypedArrayDetach.Parser (declaration distinct start)
open TypedArrayIndex.Parser (descriptor detach finish ctor zero)
open TypedArrayUpdate.Parser (Scope fields actions)

structure Context where
  family : Family
  cells : List Values.Datum
  scope : Scope
  literal : Option Fields

def top (ts : Tokens) : Option (Option (String × Fields) × Tokens) := do
  let some (name,.lc :: .word "value" :: xs) := declaration ts | return (none,ts)
  let bare : Scope := ⟨"",[],none,none,none⟩
  let (d,.semi :: rest) ← fields bare 7 {} (.word "value" :: xs) | none
  guard (d.valid && decide (Fields.full d.complete = d))
  return (some (name,d),rest)

def allocate (family : Family) (base : String) : Reader (List Values.Datum)
  | .word "new" :: .word name :: .lp :: .decimal n :: .rp :: .semi :: tail => do
    guard (name == base && decide (n ≤ 64))
    return (List.replicate n (zero family),tail)
  | ts => ctor family base none ts

def setup (ts : Tokens) : Option (Context × Tokens) := do
  let (literal,ts) ← top ts
  let (outer,ts) ← TypedArrayUpdate.Parser.before ts
  guard (outer.symbol.isNone && outer.prototype.isEmpty)
  let ((family,factory,none),xs) ← start ts | none
  guard (family == .numeric || family == .big)
  let (name,xs) ← declaration xs
  let (cells,xs) ← allocate family factory xs
  let scope : Scope := ⟨name,[factory],outer.poison,none,literal.map Prod.fst⟩
  guard (distinct scope.names)
  return (⟨family,cells,scope,literal.map Prod.snd⟩,xs)

def capture (ctx : Context) (xs : Tokens) : Option (Capture × Scope × Tokens) := do
  if let some d := ctx.literal then return (.literal d,ctx.scope,xs)
  let some (name,ts) := declaration xs | return (.empty,ctx.scope,xs)
  let (k,.semi :: rest) ← descriptor ctx.scope.sample ts | none
  return (.live k,{ctx.scope with captured := some name},rest)

def explicitDetach (ctx : Context) (xs : Tokens) : Option Program := do
  let (saved,scope,xs) ← capture ctx xs
  let (true,xs) ← detach scope.sample xs | none
  let (ops,tail) ← actions (xs.length+1) scope xs
  guard (finish false tail && ops.any TypedArrayUpdate.edits)
  return ⟨ctx.family,ctx.cells,.explicit saved,ops,none⟩

end Parser
end JsProof.Test262.TypedArrayUpdateDetach
