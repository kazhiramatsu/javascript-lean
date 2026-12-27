import Test262TypedArrayUpdateAction

/-! Accept only a complete invocation of a numeric or BigInt constructor
helper with its second factory parameter. An explicit exclusion must
spell "immutable". An unfiltered call quantifies over the helper without
the optional extension. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayUpdate
open TypedArrayBrands (Tokens)
open TypedArrayDetach.Parser (declaration start)
open TypedArrayIndex.Parser (ctor finish)

def edits : Op → Bool
  | .edit .. => true
  | _ => false

def readProgram (ts : Tokens) : Option Program := do
  let (outer,xs) ← Parser.before ts
  let ((family,base,some maker),xs) ← start xs | none
  guard (family == .numeric || family == .big)
  let (name,xs) ← declaration xs
  let (cells,xs) ← ctor family base (some maker) xs
  let env : Parser.Scope := ⟨name,base :: maker :: outer.prototype,outer.poison,outer.symbol,none⟩
  let (ops,tail) ← Parser.actions (xs.length+1) env xs
  guard (finish true tail && ops.any edits)
  let exclude := match tail with
    | [.rp,.semi] => false
    | _ => true
  return ⟨family,cells,exclude,outer.setters,ops⟩

def parse (ts : Lex.Tokens) := readProgram (Parser.kinds false ts)

end JsProof.Test262.TypedArrayUpdate
