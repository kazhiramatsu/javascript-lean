import Test262NumberRangeRun

/-! Numeric operands use the existing decimal token scanner. Recognize
division only when neither single-line nor block comment begins. Keep
the line bit until the only optional Script separators are checked. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.NumberRange
open JsProof.Test262.Runtime (Tokens)
open JsProof.Test262.Runtime.Lex (Part)
open NumberSurface (Constant constant)
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '/', '/'::tail => Runtime.Lex.read false line '/' ('/'::tail)
  | '/', '*'::tail => Runtime.Lex.read false line '/' ('*'::tail)
  | '/', '='::_ | '>', '='::_ | '<', '='::_ | '>', '>'::_ | '<', '<'::_ => none
  | '<','!'::'-'::'-'::_ => none
  | '/', tail => some (.symbol (.word "/"),tail)
  | '<', tail => some (.symbol (.word "<"),tail)
  | '>', tail => some (.symbol (.word ">"),tail)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c::cs => do
    if digit c then
      let (xs,rest) ← ObjectBox.Scanner.numeric c cs
      return ObjectBox.Scanner.emit line xs (← scan fuel false rest)
    let (p,rest) ← piece line c cs
    return p.emit line (← scan fuel p.after rest)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => JsProof.reject "numberRange" "unsupported number range token"

def separated : Tokens → Input
  | [] => []
  | ⟨.rp,_⟩ :: ⟨.word name,true⟩ :: tail =>
    if name == "assert" || name == "verifyProperty" then
      .rp :: .semi :: .word name :: separated tail
    else .rp :: .word name :: separated tail
  | t :: tail => t.lexeme :: separated tail

theorem next_assert (line : Bool) (ts : Tokens) :
    separated (⟨.rp,line⟩ :: ⟨.word "assert",true⟩ :: ts) =
      .rp :: .semi :: .word "assert" :: separated ts ∧
    separated (⟨.rp,line⟩ :: ⟨.word "assert",false⟩ :: ts) =
      .rp :: .word "assert" :: separated ts := ⟨rfl,rfl⟩

def bound : Reader Bound
  | .number n :: tail => some (.natural n,tail)
  | .tenths n p :: tail => some (.decimal n p,tail)
  | .word owner :: .dot :: .word name :: tail => do
    return (.constant (← constant owner (Assignments.ascii name)),tail)
  | _ => none

def constraint (k : Constant) (op : String) (ts : Input) : Option (Bound × Input) := do
  let (x,rest) ← bound (← consume [.word "assert",.lp,.word k.owner,.dot,.word k.name,
    .word op] ts)
  return (x,← finish rest)

def bounds (k : Constant) : Reader (Bound × Bound) := fun ts => do
  let (x,rest) ← constraint k ">" ts
  let (y,tail) ← constraint k "<" rest
  return ((x,y),tail)

end JsProof.Test262.NumberRange
