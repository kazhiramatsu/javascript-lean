import Test262DefaultsSyntax

/-!
Literal and declaration readers. All binding names pass the shared
fresh-realm check, except a class name consisting of one capital letter.
The closed initializer IIFE cannot read a variable or call user code.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Defaults
open Values
open JsProof.Test262.Runtime (Lexeme)

namespace Read

def take : List Lexeme → Tokens → Option Tokens
  | [], ts => some ts
  | _, [] => none
  | k :: ks, t :: ts => if t.lexeme = k then take ks ts else none

def semi : Tokens → Tokens
  | ⟨.semi,_⟩ :: ts => ts
  | ts => ts

def variableName (x : String) : Bool :=
  Realm.available x && !["using","async","arrayContains"].contains x

def className (x : String) : Bool :=
  match bytes x with
  | [c] => decide ('A' ≤ c ∧ c ≤ 'Z')
  | _ => false

def name : Reader String
  | ⟨.word x,_⟩ :: ts => if variableName x then some (x,ts) else none
  | _ => none

def literal : Reader Item
  | ⟨.word "undefined",_⟩ :: ts => some (.undef,ts)
  | ⟨.word "void",_⟩ :: ⟨.number 0,_⟩ :: ts => some (.undef,ts)
  | ⟨.word "true",_⟩ :: ts => some (.flag true,ts)
  | ⟨.word "false",_⟩ :: ts => some (.flag false,ts)
  | ⟨.word "NaN",_⟩ :: ts => some (.nan,ts)
  | ⟨.word "null",_⟩ :: ts => some (.null,ts)
  | ⟨.number n,_⟩ :: ts => some (.num n,ts)
  | ⟨.str s,_⟩ :: ts => some (.text s,ts)
  | _ => none

def input (ts : Tokens) : Option (Input × Tokens) := do
  if let some (v,rest) := literal ts then return (.constant v,rest)
  let (x,rest) ← name ts
  return (.localRef x,rest)

def initial : Reader Initializer
  | ⟨.lp,_⟩ :: ts => do
    let ⟨.word "new",false⟩ :: rest ← take [.word "function",.lp,.rp,.lc,.word "throw"] ts | none
    let rest ← take [.word "Test262Error",.lp,.rp,.semi,.rc,.lp,.rp,.rp] rest
    return (.throwHarness,rest)
  | ⟨.word x,_⟩ :: ⟨.addEq,_⟩ :: ⟨.number 1,_⟩ :: rest => do
    guard (variableName x)
    return (.increment x,rest)
  | ts => do
    let (a,rest) ← input ts
    return (.atom a,rest)

def formal (ts : Tokens) : Option (Formal × Tokens) := do
  let (x,rest) ← name ts
  if let ⟨.eq,_⟩ :: tail := rest then
    let (d,tail) ← initial tail
    return (⟨x,some d⟩,tail)
  return (⟨x,none⟩,rest)

-- Neither a missing argument nor a trailing comma supplies an extra
-- actual value. Empty positions inside an argument list are rejected.
def items (read : Reader α) : Nat → Reader (List α)
  | _, ⟨.rp,_⟩ :: tail => some ([],tail)
  | 0, _ => none
  | n+1, ts => do
    let (v,h :: tail) ← read ts | none
    if h.lexeme = .rp then return ([v],tail)
    guard (h.lexeme == .comma)
    let (rest,tail) ← items read n tail
    return (v::rest,tail)

def list (read : Reader α) (ts : Tokens) : Option (List α × Tokens) := do
  items read (ts.length+1) (← take [.lp] ts)

def present (x : String) : List String → Bool
  | [] => false
  | y :: rest => if x = y then true else present x rest

def unique : List String → Bool
  | [] => true
  | x :: xs => !present x xs && unique xs

def setupOne : Reader (String × Item)
  | ⟨.word "var",_⟩ :: ts => do
    let (x,⟨.eq,_⟩ :: rest) ← name ts | none
    if let ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: ⟨.semi,_⟩ :: tail := rest then
      return ((x,.obj x),tail)
    let (d,⟨.semi,_⟩ :: tail) ← literal rest | none
    return ((x,d),tail)
  | _ => none

def setup (rev : Globals) : Nat → Reader Globals
  | 0, _ => none
  | n+1, ts => do
    if let some (d,rest) := setupOne ts then return ← setup (d::rev) n rest
    return (rev.reverse,ts)

def star : Tokens → Bool × Tokens
  | ⟨.star,_⟩ :: ts => (true,ts)
  | ts => (false,ts)

def method (x : String) (ts : Tokens) : Option (Callee × Tokens) := do
  guard (className x)
  let mark := take [.word "static"] ts
  let (gen,ts) := star (mark.getD ts)
  let (key,rest) ← name ts
  guard (!["prototype","length","name","caller","bind","call","apply"].contains key)
  return (⟨x,.method mark.isSome gen key⟩,rest)

def assigned (x : String) : Reader Callee
  | ⟨.word "class",_⟩ :: ⟨.lc,_⟩ :: ts => method x ts
  | ⟨.word "function",_⟩ :: ts => do
    guard (variableName x)
    let (gen,rest) := star ts
    return (⟨x,if gen then .generator else .ordinary⟩,rest)
  | ts => do
    guard (variableName x)
    return (⟨x,.arrow⟩,ts)

def callee : Reader (Callee × Bool)
  | ⟨.word "class",_⟩ :: ⟨.word x,_⟩ :: ⟨.lc,_⟩ :: ts => do
    let (c,rest) ← method x ts
    return ((c,false),rest)
  | ⟨.word "function",_⟩ :: ts => do
    let (gen,rest) := star ts
    let (x,rest) ← name rest
    return ((⟨x,if gen then .generator else .ordinary⟩,false),rest)
  | ⟨.word "var",_⟩ :: ⟨.word x,_⟩ :: ⟨.semi,_⟩ :: ts => do
    let (c,rest) ← assigned x (← take [.word x,.eq] ts)
    return ((c,true),rest)
  | ⟨.word "var",_⟩ :: ⟨.word x,_⟩ :: ⟨.eq,_⟩ :: ts => do
    let (c,rest) ← assigned x ts
    return ((c,true),rest)
  | _ => none

def close : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: ts => take [.rp,.semi] ts
  | ts => take [.rp,.semi] ts

def assertion (ts : Tokens) : Option (Assertion × Tokens) := do
  let (x,rest) ← input ts
  let (y,rest) ← input (← take [.comma] rest)
  return (⟨x,y⟩,← close rest)

def beginCheck := take [.word "assert",.dot,.word "sameValue",.lp]

def action (ts : Tokens) : Option (Action × Tokens) := do
  if let some rest := beginCheck ts then
    let (a,tail) ← assertion rest
    return (.check a,tail)
  let (x,ts) ← name ts
  if let some rest := take [.eq,.word x,.plus,.number 1,.semi] ts then
    return (.increment x,rest)
  return (.increment x,← take [.addEq,.number 1,.semi] ts)

def body (rev : List Action) : Nat → Reader (List Action)
  | _, ⟨.rc,_⟩ :: rest => some (rev.reverse,rest)
  | 0, _ => none
  | n+1, ts => do
    let (a,rest) ← action ts
    body (a::rev) n rest

end Read
end JsProof.Test262.Defaults
