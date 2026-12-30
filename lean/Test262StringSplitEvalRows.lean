import Test262StringSplitEvalStatement

/-! Assemble the ordered table. The sample declaration and both for
bodies are required even when every separator is a primitive. -/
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

def clean (rev : Program) : Bool → Program → Option Program
  | false,[] => some rev.reverse
  | active,.blank :: xs => clean rev active xs
  | false,.beginComment :: xs => clean rev true xs
  | true,.interior :: xs => clean rev true xs
  | true,.endComment :: xs => clean rev false xs
  | true,_ => none
  | false,.interior :: _ | false,.endComment :: _ => none
  | false,.trivia :: xs => clean rev false xs
  | false,x :: xs => clean (x :: rev) false xs

structure Plan where
  sample : Text
  rows : List Row
  deriving Repr, Lean.ToExpr

inductive Pending where
  | ready | first (code : Text) | more (code : Text) (xs : List Datum) | complete

def append (code : Text) (xs : List Datum) (p : Piece) (rev : List Row) : Pending × List Row :=
  match p.comma with
  | none => (.more code (xs++p.values),rev)
  | some comma =>
    (if comma then .ready else .complete,⟨code,xs++p.values⟩ :: rev)

def gather (state : Pending × List Row) : Program → Option (List Row)
  | [] => none
  | x :: xs =>
    match state.1,x with
    | .ready,.start code => gather (.first code,state.2) xs
    | .ready,.row code p => gather (append code [] p state.2) xs
    | .first code,.continuation true p => gather (append code [] p state.2) xs
    | .more code prior,.continuation false p => gather (append code prior p state.2) xs
    | .complete,.endTable =>
      match xs with
      | [.phase 0,.phase 1,.phase 2,.phase 3,.phase 4,.phase 5,.phase 6,
         .closing,.closing,.closing,.phase 7] => some state.2.reverse
      | _ => none
    | _,_ => none

def produced (items : Program) : Option Plan := do
  let .sample raw :: .table :: rest ← clean [] false items | none
  return ⟨raw,← gather (.ready,[]) rest⟩

end JsProof.Test262.StringSplitEval
