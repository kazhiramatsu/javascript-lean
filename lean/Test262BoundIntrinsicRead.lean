import Test262BoundIntrinsicRun

/-! All arguments are primitive literals and both variable references
are bound by the header. The assignment lexer reserves gt for an
original '='. Only two adjacent occurrences may spell loose equality. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundIntrinsic
open DescriptorScripts.Parser (Reader Tokens)
open Values (Text Datum)

abbrev lexAll := SearchScripts.lexAll

def intact : Lex.Tokens → Bool
  | ⟨.gt,i,_⟩ :: ⟨.gt,j,_⟩ :: tail => i+1 == j && intact tail
  | _ :: tail => intact tail
  | [] => true

def builtin : String → Option Builtin
  | "Array" => some .array
  | "Object" => some .object
  | "String" => some .string
  | "Number" => some .number
  | "Boolean" => some .boolean
  | "Date" => some .date
  | _ => none

theorem spelling (b : Builtin) : builtin b.spelling = some b := by cases b <;> rfl

def key : DescriptorScripts.Expr → Option Text
  | .scalar s => do
    let .string k ← DescriptorScripts.asKey (← DescriptorScripts.scalarValue s) | none
    return k
  | _ => none

def finish : Tokens → Option Tokens
  | .rp :: .semi :: rest | .comma :: .text _ :: .rp :: .semi :: rest => some rest
  | _ => none

def action (out : String) : Reader Action
  | .word "assert" :: .lp :: .lp :: .word x :: .gt :: .gt :: tail => do
    guard (x == out)
    let (arg,.rp :: more) ← SearchScripts.Parser.scalar tail | none
    return (.loose (← arg.eval),← finish more)
  | ts => do
    let (s,rest) ← DescriptorScripts.Parser.statement ts
    match s with
    | .same false (.name x) (.scalar arg) =>
      guard (x == out)
      return (.same (← arg.eval),rest)
    | .same false (.typeOf (.name x)) (.scalar arg) =>
      guard (x == out)
      return (.typeOf (← arg.eval),rest)
    | .same false (.member (.name x) index) (.scalar arg) =>
      guard (x == out)
      return (.read (← key index) (← arg.eval),rest)
    | .act (.write (.name x) index (.scalar arg)) =>
      guard (x == out)
      return (.put (← key index) (← arg.eval),rest)
    | _ => none

def actions (out : String) : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (a,rest) ← action out ts
    return a :: (← actions out n rest)

def actual : Reader (List Datum) := fun ts => do
  let (xs,rest) ← DescriptorScripts.Parser.actualList ts.length ts
  return (← xs.mapM SearchScripts.Scalar.eval,rest)

def localName (x : String) :=
  Realm.scriptIdentifier x && x != "eval" && x != "arguments"

def reader : Tokens → Option (List Program)
  | .word "var" :: .word name :: .gt :: .word fn :: .dot :: .word "bind" :: .lp :: ts => do
    let b ← builtin fn
    let (vs,.semi :: .word "var" :: .word out :: .gt :: .word next :: .lp :: more) ←
      actual ts | none
    guard (localName name && localName out && next == name && out != name)
    let (xs,.semi :: tail) ← actual more | none
    return [⟨b,vs.head?.getD .undef,vs.drop 1,xs,← actions out tail.length tail⟩]
  | _ => none

def parse (ts : Lex.Tokens) : Option (List Program) := do
  guard (intact ts)
  reader (ts.map Lex.Token.kind)

theorem parsed {ts : Lex.Tokens} {p : List Program} (ok : parse ts = some p) :
    intact ts = true ∧ reader (ts.map Lex.Token.kind) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.BoundIntrinsic
