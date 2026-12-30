import Test262TemporalValueOfRun
import Test262GlobalNames

/-!
Read the full Script, preserving the boundary between the arrow head
and its token. Require real strict comparison operators and reject
unexpected call arguments, shadowing declarations and unconsumed input.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalValueOf
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalInvalid (Realm Ready)
open TemporalLex (Reader take word string endTest arrow)

abbrev Tokens := TemporalLex.Tokens

/-- Operators with no Runtime.Lexeme counterpart have distinct spellings
    outside the identifier grammar. Scan them before the normal reader. -/
def part (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '!', '='::'='::t => some (.symbol (.word "!=="),t)
  | '<', '='::t => some (.symbol (.word "<="),t)
  | '>', '='::t => some (.symbol (.word ">="),t)
  | '<', _ => some (.symbol (.word "<"),cs)
  | '>', _ => some (.symbol (.word ">"),cs)
  | _,_ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    if let some (n,t) := AsyncMeta.decimalBig c cs then
      return ⟨.big n,line⟩ :: (← scan fuel false t)
    let (p,t) ← part line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Temporal token"

def source (ts : Tokens) : Option (Source × Tokens) := do
  if let some (a,t) := TemporalConstruct.construct ts then return (.newObject a,t)
  let (f,t) ← TemporalLex.family ts
  let (s,t) ← string (← take [.dot,.word "from",.lp] t)
  return (.fromText f s,← take [.rp] t)

def declaration (ts : Tokens) : Option (Binding × Tokens) := do
  let (id,t) ← word (← take [.word "const"] ts)
  guard (JsProof.Test262.Realm.scriptIdentifier id &&
    !["Temporal","TypeError","assert","arguments","eval"].contains id)
  let (a,t) ← source (← take [.eq] t)
  return (⟨id,a⟩,← take [.semi] t)

def throwing (ts : Tokens) : Option (Probe × Tokens) := do
  let t ← take [.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] ts
  let (x,t) ← word (← arrow t)
  if let some t := take [.dot,.word "valueOf",.lp,.rp] t then
    return (.explicit x,← endTest t)
  let (op,t) ← word t
  let rel ← match op with
    | "<" => some Relation.lt
    | "<=" => some .le
    | ">" => some .gt
    | ">=" => some .ge
    | _ => none
  let (y,t) ← word t
  return (.order rel x y,← endTest t)

def equality (ts : Tokens) : Option (Probe × Tokens) := do
  let (x,t) ← word (← take [.word "sameValue",.lp] ts)
  let (neg,t) ← match take [.same] t with
    | some u => some (false,u)
    | none => (take [.word "!=="] t).map (fun u => (true,u))
  let (y,t) ← word t
  let (b,t) ← word (← take [.comma] t)
  guard (b == "true" || b == "false")
  return (.equal neg x y (b == "true"),← endTest t)

def probes : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let t ← take [.word "assert",.dot] ts
    let (q,t) ← throwing t <|> equality t
    return q::(← probes fuel t)

def rest : Nat → Reader (List Binding)
  | 0,_ => none
  | fuel+1,ts => do
    if let some (b,t) := declaration ts then
      let (bs,t) ← rest fuel t
      return (b::bs,t)
    return ([],ts)

def parse (ts : Tokens) : Option Program := do
  let (first,t) ← declaration ts
  let (bs,t) ← rest 16 t
  let qs ← probes 64 t
  guard (!qs.isEmpty)
  return ⟨first.src.owner, first::bs, qs⟩

end JsProof.Test262.TemporalValueOf
