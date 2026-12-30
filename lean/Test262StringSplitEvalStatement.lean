import Test262StringSplitEvalExpression

/-! Each outer source string is decoded by the ordinary JS literal
reader. Expected arrays can span multiple lines. A continuation must
start just after a comma and can never open a new row. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 4400000
namespace JsProof.Test262.StringSplitEval
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open RegExpModifier (Source createRx entered Entered)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpSymbolSplit (clone ops)
open RegExpTemplate (text)

structure Piece where
  values : List Datum
  comma : Option Bool
  deriving Repr, Lean.ToExpr

def fields (rev : List Datum) : Tokens → Option Piece
  | [.rb,.rb] => some ⟨rev.reverse,some false⟩
  | [.rb,.rb,.comma] => some ⟨rev.reverse,some true⟩
  | [.text s,.rb,.rb] => some ⟨(.text s :: rev).reverse,some false⟩
  | [.text s,.rb,.rb,.comma] => some ⟨(.text s :: rev).reverse,some true⟩
  | [.word "undefined",.rb,.rb] => some ⟨(.undef :: rev).reverse,some false⟩
  | [.word "undefined",.rb,.rb,.comma] => some ⟨(.undef :: rev).reverse,some true⟩
  | [.text s,.comma] => some ⟨(.text s :: rev).reverse,none⟩
  | [.word "undefined",.comma] => some ⟨(.undef :: rev).reverse,none⟩
  | .text s :: .comma :: rest => fields (.text s :: rev) rest
  | .word "undefined" :: .comma :: rest => fields (.undef :: rev) rest
  | _ => none

inductive Item where
  | blank | trivia | beginComment | interior | endComment
  | sample (pat : Text)
  | table
  | start (code : Text)
  | row (code : Text) (p : Piece)
  | continuation (beginArray : Bool) (p : Piece)
  | endTable
  | phase (n : Nat)
  | closing
  deriving Repr, Lean.ToExpr

abbrev Program := List Item

def loop : Tokens → Option Item
  | [.word "function",.word "testSplit",.lp,.rp,.lc] => some (.phase 0)
  | [.word "for",.lp,.word "var",.word i,.gt,.decimal 0,.semi,.word k,.word "<",
      .word table,.dot,.word "length",.semi,.word j,.question,.rp,.lc] => do
    guard (i = k ∧ i = j)
    match i,table with
    | "i","testCode" => some (.phase 1)
    | "j","actual" => some (.phase 5)
    | _,_ => none
  | [.word "var",.word "actual",.gt,.word "eval",.lp,.word "testCode",.lb,.word "i",
      .rb,.lb,.decimal 0,.rb,.rp,.semi] => some (.phase 2)
  | [.word "var",.word "expected",.gt,.word "testCode",.lb,.word "i",.rb,.lb,
      .decimal 1,.rb,.semi] => some (.phase 3)
  | [.word "assert",.dot,.word "sameValue",.lp,.word "actual",.dot,.word "length",
      .comma,.word "expected",.dot,.word "length",.rp,.semi] => some (.phase 4)
  | [.word "assert",.dot,.word "sameValue",.lp,.word "actual",.lb,.word "j",.rb,
      .comma,.word "expected",.lb,.word "j",.rb,.comma,.word "testCode",.lb,.word "i",
      .rb,.lb,.decimal 0,.rb,.rp,.semi] => some (.phase 6)
  | [.rc] => some .closing
  | [.word "testSplit",.lp,.rp,.semi] => some (.phase 7)
  | _ => none

def statement : Tokens → Option Item
  | [] => some .trivia
  | [.word "var",.word "ecmaSampleRe",.gt,.word spelling,.semi] => do
    return .sample (← rawPattern spelling)
  | [.word "var",.word "testCode",.gt,.lb] => some .table
  | [.lb,.text s,.comma] => some (.start s)
  | .lb :: .text s :: .comma :: .lb :: rest => do return .row s (← fields [] rest)
  | .lb :: ts => do return .continuation true (← fields [] ts)
  | .text s :: ts => do return .continuation false (← fields [] (.text s :: ts))
  | .word "undefined" :: ts => do
    return .continuation false (← fields [] (.word "undefined" :: ts))
  | [.rb,.semi] => some .endTable
  | ts => loop ts

def noClose : List Char → Bool
  | [] => true
  | '*' :: '/' :: _ => false
  | _ :: cs => noClose cs

def line (s : String) : Option Item := do
  let cs := bytes s
  guard (!cs.contains '\n')
  match cs with
  | [] => some .blank
  | ['/','*'] => some .beginComment
  | [' ','*','/'] => some .endComment
  | ' ' :: '*' :: _ => if noClose cs then some .interior else none
  | _ => statement (← lex cs)

def chunks (s : String) : Option (Array (String × Item)) := do
  let mut out := #[]
  for row in s.splitOn "\n" do
    out := out.push (row,← line row)
  return out

end JsProof.Test262.StringSplitEval
