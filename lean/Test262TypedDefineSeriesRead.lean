import Test262TypedDefineSeriesPiece

/-! Combine complete parser productions and check the helper and layout for each command. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.TypedDefineSeries
open TypedViewPlan
open TypedViewPlan.Read
open KeyedTable.Read (Reader take word)
open IteratorResize.Read (name nat)

def one : Reader Piece := fun t => do
  if let some t := take [.rc] t then return (.close,t)
  if let some a := helper t then return a
  if let some a := prologue t then return a
  if let some (n,t) := resize t then
    guard (decide (n ≤ 8))
    return (.resize n,t)
  if let some (xs,t) := TypedDefineResize.comparison "taFull" t then return (.observe xs,t)
  definition t

def pieces : Nat → Lex.Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (p,t) ← one t
    return p :: (← pieces n t)

def commands (ctx : Context) : List Piece → Option (List Command)
  | [.close] => some []
  | .resize n :: rest => do return .change n :: (← commands ctx rest)
  | .observe xs :: rest => do return .observe xs :: (← commands ctx rest)
  | .set many x i v response :: rest => do
    guard (decide (many = ctx.many) && (locate ctx.layout x).isSome)
    return .put x i v response :: (← commands ctx rest)
  | _ => none

def grouped : List Piece → Option Program
  | .helper many :: .prologue layout :: rest => do
    let ctx := Context.mk many layout
    let items ← commands ctx rest
    guard (items.any fun c => match c with | .put .. => true | _ => false)
    guard (items.any fun c => match c with | .observe .. => true | _ => false)
    return ⟨ctx,items⟩
  | _ => none

def readPiece (raw : String) : Option Piece := do
  let .ok tokens := lexAll raw | none
  let (p,[]) ← one tokens | none
  return p

def parse (ts : Lex.Tokens) : Option Program := do grouped (← pieces 160 ts)

end JsProof.Test262.TypedDefineSeries
