import Test262JSONCoercionRun
import Test262OwnCheckTerms

/-! Method bodies are closed over literal values or their own formal
argument. No writes or outward references can connect successive
inline receivers. The common closure reader checks line terminators
after return and throw, including inside comments. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONCoercion
open Objects
open OwnCheck (Element Closure)
open ProtoRealm.Read (take word Reader)
open ProxyCall.Read (assertionEnd)

abbrev lexAll := OwnCheck.lexAll

def closed (c : Closure) :=
  (c.formal.all BoundInvocation.identifier) &&
  match c.effect,c.exit with
  | .none,.raises | .none,.returns (.literal _) => true
  | .none,.returns (.ref name) => decide (c.formal = some name)
  | _,_ => false

def hook (k : Key) :=
  decide (k = Conversion.toStringKey ∨ k = Conversion.valueOfKey ∨
    k = .symbol OwnCheck.toPrimitive)

def admitted : Element → Bool
  | .getter k f => hook k && closed f
  | .field k (.function f) => hook k && closed f
  | .field k (.value (.primitive _)) => hook k
  | _ => false

def member (ts : Runtime.Tokens) : Option (Element × Runtime.Tokens) := do
  let candidate ←
    match take [.lb,.word "Symbol",.dot,.word "toPrimitive",.rb,.colon] ts with
    | some tail => do
      let (v,rest) ← OwnCheck.Read.value tail
      return (Element.field (.symbol OwnCheck.toPrimitive) v,rest)
    | none => OwnCheck.Read.element ts
  guard (admitted candidate.1)
  return candidate

def call (ts : Runtime.Tokens) : Option (List Element × Runtime.Tokens) := do
  let ts ← take [.word "JSON",.dot,.word "parse",.lp,.lc] ts
  let (fields,ts) ← OwnCheck.Read.sequence member ts.length ts
  return (fields,← take [.rp] ts)

def expect (fields : List Element) (ts : Runtime.Tokens) : Option (Query × Runtime.Tokens) := do
  let (.primitive d,ts) ← ProxyOrigin.Read.literal (← take [.comma] ts) | none
  return (⟨fields,.json (.same (.plain d))⟩,← assertionEnd ts)

def error : String → Option Expect
  | "Test262Error" => some .userError
  | "TypeError" => some .typeError
  | "SyntaxError" => some (.json .syntaxError)
  | _ => none

def statement (ts : Runtime.Tokens) : Option (Query × Runtime.Tokens) := do
  if let some ts := take [.word "var"] ts then
    let (name,ts) ← word ts
    guard (BoundInvocation.identifier name)
    let (fields,ts) ← call (← take [.eq] ts)
    let ts ← take [.semi,.word "assert",.dot,.word "sameValue",.lp,.word name] ts
    expect fields ts
  else if let some ts := take [.word "assert",.dot,.word "sameValue",.lp] ts then
    let (fields,ts) ← call ts
    expect fields ts
  else
    let (kind,ts) ← word (← take [.word "assert",.dot,.word "throws",.lp] ts)
    let want ← error kind
    let ts ← take [.comma,.word "function",.lp,.rp,.lc] ts
    let (fields,ts) ← call ts
    let ts ← take [.semi,.rc] ts <|> take [.rc] ts
    return (⟨fields,want⟩,← assertionEnd ts)

def statements : Nat → Runtime.Tokens → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | fuel+1,ts => do
    let (q,tail) ← statement ts
    return q::(← statements fuel tail)

def parse (ts : Runtime.Tokens) := statements (ts.length+1) ts

end JsProof.Test262.JSONCoercion
