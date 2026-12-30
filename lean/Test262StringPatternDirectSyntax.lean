import Test262StringPatternDirectRun

/-! Parse both calls in a comparison and its error diagnostic.
Only the first is evaluated when the comparison succeeds. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringPatternDirect.Parser
open TypedArrayBrands (Tokens Reader)
open StringPatternPair.Parser (input argument Local)
open StringPattern.Parser (primitive)
open StringPattern (Method)

def immediate : Tokens → Option Tokens
  | .rc::.lp::.rp::t | .semi::.rc::.lp::.rp::t => some t
  | _ => none

def receiver : Option Local → Reader Subject
  | none,.word "function"::.lp::.rp::.lc::.word "return"::.text s::t => do
    return (.immediate s,← immediate t)
  | ref,t => do
    let (x,t) ← input ref t
    return (.direct x,t)

def method : String → Option Method
  | "match" => some .matching
  | "search" => some .search
  | _ => none

def expression (ref : Option Local) (ts : Tokens) : Option (Subject × Invocation × Tokens) := do
  let (s,.dot::.word id::.lp::t) ← receiver ref ts | none
  let m ← method id
  let (p,t) ← argument t
  if let .declared _ := p then none
  return (s,⟨m,p⟩,t)

def projected (ref : Option Local) (ts : Tokens) : Option (Subject × Invocation × Tokens) := do
  let (s,v,t) ← expression ref ts
  match v.method,t with
  | .search,_ => return (s,v,t)
  | .matching,.lb::.decimal 0::.rb::u => return (s,v,u)
  | _,_ => none

def operator : Reader Bool
  | .word "!=="::t => some (true,t)
  | .equal false true::t => some (false,t)
  | _ => none

def message (ref : Option Local) : Tokens → Option Tokens
  | .rp::.semi::.rc::t => some t
  | .sign false::.lp::t => do
    let (_,_,.rp::.rp::.semi::.rc::t) ← projected ref t | none
    return t
  | .sign false::t => do
    let (_,_,.rp::.semi::.rc::t) ← projected ref t | none
    return t
  | _ => none

def branch (ref : Option Local) : Reader (Subject × Test)
  | .word "if"::.lp::t => do
    let (s,inv,t) ← projected ref t
    let (strict,t) ← operator t
    let (d,.rp::.lc::.word "throw"::.word "new"::.word "Test262Error"::.lp::.text _::t) ←
      primitive t | none
    return ((s,⟨inv,strict,d⟩),← message ref t)
  | _ => none

def tail : Nat → Tokens → Option (List (Values.Text × Test))
  | _,[] => some []
  | n+1,t => do
    let ((.direct (.text s .literal),r),t) ← branch none t | none
    guard (StringPattern.charRange s && s.length ≤ 192)
    return (s,r)::(← tail n t)
  | _,_ => none

end JsProof.Test262.StringPatternDirect.Parser
