import Test262DescriptorCallbacksRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorCallbacks
open DescriptorScripts.Parser (Tokens Reader)
abbrev lexAll := SearchScripts.lexAll
abbrev intact := DescriptorScripts.contiguous

def binding (x : String) : Bool :=
  DescriptorScripts.localName x && !["eval","arguments","this","undefined"].contains x

def simple : Expression → Bool
  | .scalar _ => true
  | .name x => binding x
  | _ => false

def staticKey : Expression → Bool
  | .scalar (.constant (.text name)) => DescriptorScripts.ordinaryName name
  | .scalar (.constant (.whole false n)) => n < 4294967295
  | _ => false

def literal : Expression → Bool
  | .literal => true
  | .field prev k v => DescriptorScripts.ordinaryName k && literal prev && simple v
  | _ => false

def observable : Expression → Bool
  | .member (.name x) k | .apply .own (.name x) k _ |
    .apply .descriptor (.name x) k _ => binding x && staticKey k
  | .typeOf v => observable v
  | v => simple v

def initializer : Expression → Bool
  | .actuals _ => true
  | .apply .descriptor (.name x) k _ => binding x && staticKey k
  | v => simple v || literal v

def term : Reader Term
  | .word "this" :: tail => some (.receiver,tail)
  | ts => do
    if let some (s,tail) := SearchScripts.Parser.scalar ts then
      return (.scalar s,tail)
    else
      let .word x :: tail := ts | none
      guard (binding x)
      return (.name x,tail)

def body : Nat → Reader (List (String × Term) × Term)
  | _,.rc :: tail => some (([],.scalar (.constant .undef)),tail)
  | _,.word "return" :: ts => do
    let (v,.semi :: .rc :: rest) ← term ts | none
    return (([],v),rest)
  | n+1,.word x :: .gt :: ts => do
    guard (binding x)
    let (v,.semi :: more) ← term ts | none
    let ((writes,ret),rest) ← body n more
    return (((x,v)::writes,ret),rest)
  | _,_ => none

def method : Reader Method
  | .lp :: ts => do
    let (params,.lc :: tail) ← DescriptorScripts.Parser.formals ts.length ts | none
    guard (params.all binding)
    let ((writes,ret),rest) ← body tail.length tail
    return (⟨params,writes,ret⟩,rest)
  | _ => none

def origin : Reader Origin
  | .word "function" :: ts => do
    let (m,tail) ← method ts
    return (.inline m,tail)
  | .word x :: ts => do
    guard (binding x)
    return (.named x,ts)
  | _ => none

def name (many : Bool) : Reader Values.Text
  | .lc :: ts => do
    guard many
    let (key,.colon :: tail) ← DescriptorScripts.Parser.fieldKey ts | none
    return (key,tail)
  | ts => do
    guard (!many)
    match ts with
    | .text _ :: _ | .decimal _ :: _ =>
      let (key,.comma :: tail) ← DescriptorScripts.Parser.fieldKey ts | none
      return (key,tail)
    | _ => none

def command : Reader Statement
  | .word "var" :: .word x :: .gt :: .word "function" :: ts => do
    guard (binding x)
    let (m,.semi :: tail) ← method ts | none
    return (.method x m,tail)
  | .word "Object" :: .dot :: .word op :: .lp :: .word x :: .comma :: ts => do
    let many := op == "defineProperties"
    guard (binding x && (many || op == "defineProperty"))
    let (key,.lc :: .word kind :: .colon :: more) ← name many ts | none
    guard (DescriptorScripts.ordinaryName key && (kind == "get" || kind == "set"))
    let (source,.rc :: tail) ← origin more | none
    let suffix ← if many then do
        let .rc :: rest := tail | none
        pure rest
      else pure tail
    let .rp :: .semi :: rest := suffix | none
    return (.install ⟨many,x,key,kind == "set",source⟩,rest)
  | ts => do
    let (s,tail) ← DescriptorScripts.Parser.statement ts
    match s with
    | .declare x (some e) =>
      guard (binding x && initializer e)
      return (.init x e,tail)
    | .act (.write (.name x) k v) =>
      guard (binding x && staticKey k && simple v)
      return (.write x k v,tail)
    | .check e =>
      guard (observable e)
      return (.check e,tail)
    | .same neg left right =>
      guard (observable left && observable right)
      return (.same neg left right,tail)
    | _ => none

def reader : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (first,rest) ← command ts
    return first :: (← reader n rest)

def parse (ts : Lex.Tokens) : Option (List Statement) := do
  guard (intact ts)
  reader ts.length (ts.map Lex.Token.kind)

theorem parsed {ts : Lex.Tokens} {p : List Statement} (ok : parse ts = some p) :
    intact ts = true ∧ reader ts.length (ts.map Lex.Token.kind) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.DescriptorCallbacks
