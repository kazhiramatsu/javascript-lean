import Test262NumericGlobalsTrace
import Test262BufferSlotsRead

/-!
Read the closed getter/ordinary and exotic-conversion subset. All assignments, assertion calls, object and symbol uses and counter resets are consumed. Return and throw check line terminators. A mixed global-function name is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericGlobals
open JsProof.Values JsProof.Objects
open JsProof.Test262.NumericGlobals
open JsProof.Objects.Conversion (valueOfKey toStringKey)

open JsProof.Test262.Runtime (Lexeme Tokens)
open BufferSlots.Read (take finish)

def lex := BufferSlots.lex

namespace Read
abbrev Terms := List Lexeme
abbrev Parser (A : Type) := Tokens → Option (A × Tokens)

def bind (name : String) : Terms := [.word "var",.word name,.eq]
def funOpen : Terms := [.word "function",.lp,.rp,.lc]
def key : Terms := [.word "Symbol",.dot,.word "toPrimitive"]
def put : Terms := [.word "obj",.lb] ++ key ++ [.rb,.eq]
def declared : Terms := bind "obj" ++ [.lc,.rc,.semi]
def same : Terms := [.word "assert",.dot,.word "sameValue",.lp]
def call (p : Predicate) (name : String) : Terms := [.word p.name,.lp,.word name,.rp]
def raise : Terms := funOpen ++
  [.word "throw",.word "new",.word "Test262Error",.lp,.rp,.semi,.rc]

def throws (p : Predicate) (name user : String) (ts : Tokens) : Option Tokens := do
  let ts ← take ([.word "assert",.dot,.word "throws",.lp,.word user,.comma] ++
    funOpen ++ call p name ++ [.semi,.rc]) ts
  finish ts

def field (name : String) (f : Terms) : Terms := [.word name,.colon] ++ f

def paired (p : Predicate) (ts : Tokens) : Option (List Action) := do
  let ts ← take (bind "obj1" ++ [.lc] ++ field "valueOf" raise ++ [.rc,.semi] ++
    bind "obj2" ++ [.lc] ++ field "toString" raise ++ [.rc,.semi]) ts
  let ts ← throws p "obj1" "Test262Error" ts
  let [] ← throws p "obj2" "Test262Error" ts | none
  return [.left,.right]

def accessor (p : Predicate) (ts : Tokens) : Option (List Action) := do
  let ts ← take (bind "obj" ++ [.word "Object",.dot,.word "defineProperty",.lp,.lc,.rc,.comma] ++
    key ++ [.comma,.lc] ++ field "get" raise ++ [.rc,.rp,.semi]) ts
  let [] ← throws p "obj" "Test262Error" ts | none
  return [.getter]

def rawSymbol (p : Predicate) (ts : Tokens) : Option (List Action) := do
  let ts ← take (bind "s" ++ [.word "Symbol",.lp,.number 1,.rp,.semi]) ts
  let [] ← throws p "s" "TypeError" ts | none
  return [.symbol]

def invalid : Parser Invalid
  | ⟨.number 42,_⟩::ts => some (.number,ts)
  | ⟨.str [],_⟩::ts => some (.text,ts)
  | ⟨.word "true",_⟩::ts => some (.boolean,ts)
  | ⟨.lc,_⟩::⟨.rc,_⟩::ts => some (.object,ts)
  | ts => do return (.symbol,← take key ts)

def bad (p : Predicate) : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (v,ts) ← invalid (← take put ts)
    let tail ← throws p "obj" "TypeError" (← take [.semi] ts)
    let rest ← bad p n tail
    return (.rejects v::rest)

def single (p : Predicate) (ts : Tokens) : Option (List Action) := do
  let ts ← take (put ++ funOpen) ts
  let op ← match ts with
    | ⟨.word "throw",_⟩::tail => do
      let tail ← take [.word "new",.word "Test262Error",.lp,.rp] tail
      pure (Action.throws,"Test262Error",tail)
    | ⟨.word "return",_⟩::⟨.lb,_⟩::tail => do
      let tail ← take [.number 42,.rb] tail
      pure (Action.object,"TypeError",tail)
    | ⟨.word "return",_⟩::tail => do pure (Action.returnsSymbol,"TypeError",← take key tail)
    | _ => none
  let [] ← throws p "obj" op.2.1 (← take [.semi,.rc,.semi] op.2.2) | none
  return [op.1]

def flag : Parser Bool
  | ⟨.word "true",_⟩::ts => some (true,ts)
  | ⟨.word "false",_⟩::ts => some (false,ts)
  | _ => none

def scalar : Parser Datum
  | ⟨.number n,_⟩::ts => do
    guard (n < 2^32)
    return (.number (.ofNat n),ts)
  | ⟨.str s,_⟩::ts => some (.text s,ts)
  | ⟨.word "Infinity",_⟩::ts => some (.number .posInfinity,ts)
  | ⟨.minus,_⟩::⟨.word "Infinity",_⟩::ts => some (.number .negInfinity,ts)
  | ⟨.word "NaN",_⟩::ts => some (.number .nan,ts)
  | ⟨.word "null",_⟩::ts => some (.null,ts)
  | ⟨.word "undefined",_⟩::ts => some (.undef,ts)
  | ts => do
    let (v,ts) ← flag ts
    return (.flag v,ts)

def countBody : Terms := put ++ funOpen ++
  [.word "called",.addEq,.number 1,.semi,.word "return"]

def counted (p : Predicate) : Parser Action := fun ts => do
  let (d,ts) ← scalar (← take countBody ts)
  let (b,ts) ← flag (← take ([.semi,.rc,.semi] ++ same ++ call p "obj" ++ [.comma]) ts)
  let ts ← take (same ++ [.word "called",.comma,.number 1]) (← finish ts)
  return (.counts d b,← finish ts)

def reset : Terms := [.word "called",.eq,.number 0,.semi]
def poison : Terms := funOpen ++
  [.word "called",.eq,.word "NaN",.semi,.word "return",.word "Infinity",.semi,.rc]
def beginCount : Terms := [.word "var"] ++ reset ++ bind "obj" ++ [.lc] ++ field "valueOf" poison ++
  [.comma] ++ field "toString" poison ++ [.rc,.semi]

def many (p : Predicate) : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (row,tail) ← counted p (← take reset ts)
    let rest ← many p n tail
    return (row::rest)

def checks (p : Predicate) (ts : Tokens) : Option (List Action) := do
  let (first,ts) ← counted p (← take beginCount ts)
  let rest ← many p (ts.length+1) ts
  return (first::rest)

/-- The grammar requires a value after every return and throw. -/
def lines : Bool → Tokens → Bool
  | prev,[] => !prev
  | prev,t::ts => !(prev && t.line) &&
    lines (decide (t.lexeme = .word "throw" ∨ t.lexeme = .word "return")) ts

def plan (p : Predicate) (ts : Tokens) : Option Program := do
  match ts with
  | ⟨.word "var",_⟩::⟨.word "s",_⟩::_ => return ⟨p,.empty,← rawSymbol p ts⟩
  | ⟨.word "var",_⟩::⟨.word "obj1",_⟩::_ => return ⟨p,.ordinaryThrows,← paired p ts⟩
  | ⟨.word "var",_⟩::⟨.word "called",_⟩::_ => return ⟨p,.poisoned,← checks p ts⟩
  | ⟨.word "var",_⟩::⟨.word "obj",_⟩::_::⟨.word "Object",_⟩::_ =>
    return ⟨p,.accessor,← accessor p ts⟩
  | _ =>
    let ts ← take declared ts
    let actions ← single p ts <|> bad p (ts.length+1) ts
    guard (actions ≠ [])
    return ⟨p,.empty,actions⟩

end Read

def parse (ts : Tokens) : Option Program := do
  guard (Read.lines false ts)
  let p := if ts.any (fun t => decide (t.lexeme = .word "isNaN")) then Predicate.nan else .finite
  Read.plan p ts

end JsProof.Test262.NumericGlobals
