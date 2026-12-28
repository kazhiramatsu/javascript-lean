import Test262RegExpSplitDynamicAccess

/-! Separate mutable variables, named result records, a receiver and
an optional stored splitter. Only the receiver may be assigned a
species function. A name returned by that function must have a
previous splitter declaration. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpSplitDynamic.Parser
open Values (Datum)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)
open BoxedMethod.Parser (literal)
open RegExpSplitBorrow.Parser (assigned)
open RegExpWord.Parser (fresh)

def initObject (s : Scope) (name : String) : Reader (Scope × Initializer)
  | .word "constructor" :: .colon :: .word "function" :: .lp :: .rp :: .lc ::
      .rc :: .rc :: .semi :: xs => do
    guard s.receiver.isNone
    return (({s with receiver := some name},.receiver),xs)
  | ts => do
    if let some (m,.semi :: tail) := machine s (some name) ts then
      guard s.splitter.isNone
      return (({s with splitter := some name},.machine m),tail)
    let (fields,.semi :: xs) ← record s ts | none
    return (({s with records := name :: s.records},.record fields),xs)

def init (s : Scope) (name : String) : Reader (Scope × Initializer)
  | .semi :: xs => some (({s with variables := name :: s.variables},.value .undef),xs)
  | .gt :: .lc :: xs => initObject s name xs
  | .gt :: xs => do
    let (d,.semi :: tail) ← literal xs | none
    return (({s with variables := name :: s.variables},.value d),tail)
  | _ => none

def declarations (s : Scope) (rev : List Decl) : Nat → Reader (Scope × List Decl)
  | k+1,.word "var" :: .word name :: xs => do
    guard (fresh s.used name)
    let ((next,e),tail) ← init {s with used := name :: s.used} name xs
    declarations next ((name,e) :: rev) k tail
  | _,xs => some ((s,rev.reverse),xs)

def returned (s : Scope) : Reader Target
  | .lc :: xs => do
    let (b,tail) ← machine s none xs
    return (.fresh b,tail)
  | .word name :: xs => do
    guard (s.splitter = some name)
    return (.held name,xs)
  | _ => none

def factory (s : Scope) (name : String) (ts : Tokens) : Option (Target × Tokens) := do
  let .rp :: .lc :: .word "return" :: xs ← assigned name ts | none
  let (target,tail) ← returned s xs
  let .semi :: rest ← blockEnd tail | none
  return (target,rest)

end JsProof.Test262.RegExpSplitDynamic.Parser
