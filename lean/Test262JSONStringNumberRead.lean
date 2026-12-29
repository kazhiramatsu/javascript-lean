import Test262JSONStringNumberTable

/-! Bind a complete array of pairs, one indexed loop and all assertions.
The decimal scanner consumes a contiguous spelling, including any
exponent sign. It never converts the quoted answer to a numeric input. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.JSONStringNumber
open JsProof.Test262.Runtime (Tokens Lexeme)
open BoundInvocation (Reader Input)
open ObjectBox.Scanner (digits)
open PrototypeGuards (consume)
open Values (Text)

def fraction : List Char → Option (List Char × List Char)
  | '.' :: rest => do
    let (ns,tail) := digits rest
    guard (!ns.isEmpty)
    return ('.'::ns,tail)
  | tail => some ([],tail)

def power : List Char → Option (List Char × List Char)
  | c :: rest => do
    if c != 'e' && c != 'E' then return ([],c::rest)
    let (sign,rest) := match rest with
      | '+' :: more => (['+'],more)
      | '-' :: more => (['-'],more)
      | tail => ([],tail)
    let (ns,tail) := digits rest
    guard (!ns.isEmpty)
    return (c::(sign ++ ns),tail)
  | [] => some ([],[])

def decimal (c : Char) (cs : List Char) : Option (List Lexeme × List Char) := do
  let (ns,cs) := digits cs
  guard (digit c && (c != '0' || ns.isEmpty))
  let (frac,cs) ← fraction cs
  let (exp,tail) ← power cs
  guard (!tail.head?.any idPart)
  let raw := c::(ns ++ frac ++ exp)
  guard (raw.length ≤ 128)
  let tag := match raw with
    | ['0'] => [.number 0]
    | ['1'] => [.number 1]
    | _ => [.word "#decimal",.str (raw.map Char.toNat)]
  return (tag,tail)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    if digit c then
      let (ts,rest) ← decimal c cs
      return ObjectBox.Scanner.emit line ts (← scan n false rest)
    let (part,rest) ← NumberRange.piece line c cs
    return part.emit line (← scan n part.after rest)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => JsProof.reject "decimal" "unsupported decimal token"
  | some ts => .ok ts

def magnitude (negative : Bool) : Reader JSONDecimal.Literal
  | .number 0 :: rest => some (⟨negative,0,0⟩,rest)
  | .number 1 :: rest => some (⟨negative,1,0⟩,rest)
  | .word "#decimal" :: .str raw :: rest => do return (← JSONDecimal.literal negative raw,rest)
  | _ => none

def operand : Reader JSONDecimal.Literal
  | .minus :: ts => magnitude true ts
  | ts => magnitude false ts

def expression (ts : Input) : Option (JSONDecimal.Expr × Input) := do
  let (x,ts) ← operand ts
  if let .plus :: ts := ts then
    let (y,ts) ← operand ts
    return (.sum x y,ts)
  return (.atom x,ts)

def rows : Nat → Reader (List Row)
  | 0,_ => none
  | _+1,.rb :: tail => some ([],tail)
  | n+1,.lb :: ts => do
    let (v,.comma :: .str s :: .rb :: ts) ← expression ts | none
    match ts with
    | .rb :: tail => return ([⟨v,s⟩],tail)
    | .comma :: ts =>
      let (xs,tail) ← rows n ts
      return (⟨v,s⟩::xs,tail)
    | _ => none
  | _+1,_ => none

def closed (name : String) : Nat → JSONStringValue.Term → Bool
  | 0,_ => false
  | _+1,.variableRef actual => name == actual
  | n+1,.array vs => vs.all (fun v => v.any (closed name n))
  | n+1,.record vs => vs.all (fun v => closed name n v.2)
  | _+1,_ => false

def format (slot : String) : Nat → Reader Format
  | 0,_ => none
  | n+1,ts => do
    let (x,ts) ← match ts with
      | .str text :: rest => some (some text,rest)
      | .word name :: rest => if name == slot then some (none,rest) else none
      | _ => none
    if let .plus :: ts := ts then
      let (more,tail) ← format slot n ts
      return (x::more,tail)
    return ([x],ts)

def assertions (value answer : String) : Nat → Input → Option (List Assertion)
  | 0,_ => none
  | _+1,[.rc] => some []
  | n+1,ts => do
    let ts ← consume [.word "assert",.dot,.word "sameValue",.lp,.word "JSON",.dot,
      .word "stringify",.lp] ts
    let (term,.rp :: .comma :: ts) ← JSONStringify.term 16 ts | none
    guard (closed value 16 term)
    let (expectation,.comma :: ts) ← format answer 64 ts | none
    let (diagnostic,.rp :: .semi :: ts) ← format answer 64 ts | none
    return ⟨term,expectation,diagnostic⟩::(← assertions value answer n ts)

def binding (table index : String) (slot : Nat) : Reader String
  | .word "var" :: .word name :: .eq :: ts => do
    let rest ← consume [.word table,.lb,.word index,.rb,.lb,.number slot,.rb,.semi] ts
    return (name,rest)
  | _ => none

def fieldToken : Lexeme → Bool
  | .word "<" | .word ">" | .word "/" => false
  | _ => true

def parse (tokens : Tokens) : Option Program := do
  guard (tokens.all fun t => !(t.line && decide (t.lexeme = .increment)))
  let items : Input := tokens.map (·.lexeme)
  let .word "var" :: .word table :: .eq :: .lb :: ts := items | none
  let (rs,.semi :: .word "for" :: .lp :: .word "var" :: .word index :: ts) ← rows 129 ts | none
  guard (!rs.isEmpty)
  let ts ← consume [.eq,.number 0,.semi,.word index,.word "<",.word table,.dot,.word "length",
    .semi,.word index,.increment,.rp,.lc] ts
  let (value,ts) ← binding table index 0 ts
  let (answer,ts) ← binding table index 1 ts
  guard (BoundInvocation.distinct [table,index,value,answer] && ts.all fieldToken)
  let qs ← assertions value answer 17 ts
  guard (!qs.isEmpty)
  return ⟨rs,⟨value,qs⟩⟩

end JsProof.Test262.JSONStringNumber
