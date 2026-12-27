import Test262WriteGetterRead
import Test262WriteExec

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.Write

open JsProof.Test262.Destructuring.Read

namespace Decode

def varItems : Nat → Reader (List Preparation)
  | 0, _ => none
  | n+1, ts => do
    let (x,tail) ← targetId ts
    let (init,t :: more) ← (match tail with
      | ⟨.eq,_⟩ :: rest => do
        let (v,tail) ← value rest
        return ([Preparation.reserve x, .action (.declare x false v)],tail)
      | _ => some ([Preparation.reserve x],tail)) | none
    if t.lexeme = .semi then return (init,more)
    if t.lexeme != .comma then
      let rest ← Runtime.Parse.endStmt (t :: more)
      return (init,rest)
    let (others,last) ← varItems n more
    return (init ++ others,last)

def fixed (ts : Tokens) : Option (Preparation × Tokens) := do
  let ts ← take [.word "Object",.dot,.word "defineProperty",.lp] ts
  let (x,⟨.comma,_⟩ :: ⟨.str units,_⟩ :: more) ← variableId ts | none
  let k ← stringName units
  let (v,tail) ← literal (← take [.comma,.lc,.word "value",.colon] more)
  let ⟨.comma,_⟩ :: ⟨.word field,_⟩ :: tail := tail | none
  guard (field = "configurable" || field = "writable")
  let tail ← take [.colon,.word "false",.comma,.word "enumerable",.colon,.word "true",
    .rc,.rp,.semi] tail
  return (.define x (.name k) v,tail)

def prepareAssignment (ts : Tokens) : Option (Preparation × Tokens) := do
  let (x,more) ← variableId ts
  if let ⟨.dot,_⟩ :: ⟨.word k,_⟩ :: ⟨.eq,_⟩ :: more := more then
    guard (fieldName k)
    let (v,⟨.semi,_⟩ :: rest) ← literal more | none
    return (.initializeSetter x (.name k) v,rest)
  let ⟨.eq,_⟩ :: ⟨.lc,_⟩ :: more := more | none
  let (v,tail) ← accessor more
  return (.assign x v,← Runtime.Parse.endStmt tail)

def boundGenerator (ts : Tokens) : Option (Preparation × Tokens) := do
  let (x,more) ← variableId ts
  let (gen,more) ← star (← take [.eq,.word "function"] more)
  let (fn,rest) ← fnBody gen more
  guard (gen || !fn.code.isEmpty)
  let rest ← Runtime.Parse.endStmt rest
  return (.action (.routine x fn),rest)

def setupGroup : Reader (List Preparation)
  | ⟨.word "var",_⟩ :: ts => do
    if let some (gen,tail) := boundGenerator ts then return ([gen],tail)
    if let some r := iteratorObject ts <|> getterObject ts then return r
    varItems (ts.length+1) ts
  | ⟨.word "const",_⟩ :: ts => do
    let (x,⟨.eq,_⟩ :: more) ← variableId ts | none
    let (v,⟨.semi,_⟩ :: rest) ← value more | none
    return ([.action (.declare x true v)],rest)
  | ⟨.word "let",_⟩ :: ts => do
    let (x,⟨.semi,_⟩ :: rest) ← variableId ts | none
    return ([.mutableLocal x (.atom (.const .undef))],rest)
  | ts => do
    if let some (s,rest) := fixed ts <|> defineGetter ts <|> prepareAssignment ts <|> forwarded ts <|>
        userErrorDeclaration ts then return ([s],rest)
    let (s,rest) ← setupItem ts
    return ([.action s],rest)

def declarations : Nat → Reader (List Preparation)
  | 0, _ => none
  | n+1, ts => do
    let some (items,more) := setupGroup ts | return ([],ts)
    let (rest,tail) ← declarations n more
    return (items ++ rest,tail)

def descriptor (ts : Tokens) : Option (Observation × Tokens) := do
  let ⟨.lp,_⟩ :: more := ts | none
  let (x,⟨.comma,_⟩ :: ⟨.str units,_⟩ :: tail) ← variableId more | none
  let k ← stringKey units
  let ts ← take [.comma,.lc] tail
  if k == .name "name" then
    if let some more := take [.word "enumerable",.colon,.word "false",.comma,
        .word "writable",.colon,.word "false",.comma,
        .word "configurable",.colon,.word "true",.comma,.word "value",.colon] ts then
      let ⟨.str name,_⟩ :: ⟨.rc,_⟩ :: tail := more | none
      return (.name x name,← finishCall tail)
  let (value,ts) ← (match ts with
    | ⟨.word "value",_⟩ :: ⟨.colon,_⟩ :: more => do
      let (v,⟨.comma,_⟩ :: rest) ← literal more | none
      return (some v,rest)
    | _ => some (none,ts))
  let ts ← take [.word "enumerable",.colon,.word "true",.comma,
    .word "writable",.colon,.word "true",.comma,
    .word "configurable",.colon,.word "true"] ts
  if let some more := take [.comma,.word "value",.colon] ts then
    guard value.isNone
    let (v,⟨.rc,_⟩ :: rest) ← literal more | none
    return (.data x k (some v),← finishCall rest)
  return (.data x k value, ← finishCall (← take [.rc] ts))

def check (ts : Tokens) : Option (Observation × Tokens) := do
  if let ⟨.word "verifyProperty",_⟩ :: more := ts then return ← descriptor more
  if let some r := keyList ts then return r
  if let some more := take [.word "assert",.dot,.word "sameValue",.lp] ts then
    if let some (obs,tail) := keyCount more then return (obs,← finishCall tail)
    if let some (x,tail) := targetId more then
      if special x then
        let (rhs,tail) ← ref (← take [.comma] tail)
        return (.basic (.compare true (.read x) none rhs),← finishCall tail)
      if let ⟨.dot,_⟩ :: ⟨.word k,_⟩ :: ⟨.lb,_⟩ :: ⟨.number i,_⟩ ::
          ⟨.rb,_⟩ :: ⟨.comma,_⟩ :: rest := tail then
        guard (fieldName k)
        let (rhs,tail) ← ref rest
        return (.chain x (.name k) (.index i) rhs,← finishCall tail)
      if let ⟨.dot,_⟩ :: ⟨.word k,_⟩ :: ⟨.dot,_⟩ :: ⟨.word j,_⟩ :: ⟨.comma,_⟩ :: rest := tail then
        guard (fieldName k && fieldName j)
        let (rhs,tail) ← ref rest
        return (.chain x (.name k) (.name j) rhs,← finishCall tail)
    if let some (x, ⟨.lb,_⟩ :: ⟨.str k,_⟩ :: ⟨.rb,_⟩ :: ⟨.comma,_⟩ :: rest) := variableId more then
      let (rhs,tail) ← ref rest
      return (.basic (.compare true (.read x) (some (← stringKey k)) rhs),← finishCall tail)
    if let some tail := take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] more then
      let (x,⟨.comma,_⟩ :: ⟨.str k,_⟩ :: rest) ← variableId tail | none
      return (.missing x (← stringKey k),← finishCall (← take [.rp,.comma,.word "undefined"] rest))
    if let ⟨.word "typeof",_⟩ :: tail := more then
      let (x,⟨.comma,_⟩ :: ⟨.str s,_⟩ :: rest) ← variableId tail | none
      guard (s = (bytes "object").map Char.toNat)
      return (.typeObject x,← finishCall rest)
  if let some more := take [.word "assert",.lp] ts then
    if let ⟨.bang,_⟩ :: ⟨.bang,_⟩ :: tail := more then
      let (x,more) ← variableId tail
      if let ⟨.dot,_⟩ :: ⟨.word k,_⟩ :: rest := more then
        guard (fieldName k)
        return (.truthy x (.name k),← finishCall rest)
      return (.coerced x,← finishCall more)
    if let ⟨.bang,_⟩ :: tail := more then
      let (x,rest) ← variableId tail
      return (.falsy x,← finishCall rest)
    if let some (x,tail) := variableId more then
      if let some rest := take [.word "instanceof",.word "Object"] tail then
        return (.instance x,← finishCall rest)
      if let some rest := take [.dot,.word "name",.word "!=="] tail then
        let ⟨.str s,_⟩ :: more := rest | none
        return (.basic (.compare false (.read x) (some (.name "name")) (.const (.str s))),
          ← finishCall more)
  let (t,more) ← statement ts
  return (.basic t,more)

def observations : Nat → Reader (List Observation)
  | 0, _ => none
  | n+1, ts => do
    let some (test,more) := check ts | return ([],ts)
    let (others,rest) ← observations n more
    return (test :: others,rest)

def endOfScript (ts : Tokens) : Option (List Observation × Option String) := do
  let (checks,tail) ← observations (ts.length+1) ts
  if tail.isEmpty then return (checks,none)
  let (x,[⟨.semi,_⟩]) ← variableId (← take [.word "let"] tail) | none
  return (checks,some x)

def endProgram (p : Program) (ts : Tokens) : Option Program := do
  if p.expected.isSome then
    let (following,more) ← observations (ts.length+1) ts
    let (checks,pending) ← endOfScript (← errorEnd more)
    return {p with following, after := checks, pending}
  let (checks,pending) ← endOfScript ts
  return {p with after := checks, pending}

def forHead (setup : List Preparation) (expected : Option Error) (ts : Tokens) : Option Program := do
  let ts ← take [.lp] ts
  let ((target,_),rest) ← targetPattern ts
  let (argument,more) ← value (← take [.word "of"] rest)
  let ts ← take [.rp,.lc] more
  let (body,⟨.rc,_⟩ :: ts) ← observations (ts.length+1) ts | none
  endProgram {setup, statement := .forOf,target,argument,body,expected} ts

def assignment (setup : List Preparation) (expected : Option Error) (result : Option String)
    (ts : Tokens) : Option Program := do
  let ((target,_),⟨.eq,_⟩ :: rest) ← targetPattern ts | none
  let (argument,⟨.semi,_⟩ :: rest) ← value rest | none
  endProgram {setup, statement := .assign result,target,argument,expected} rest

def main (setup : List Preparation) (ts : Tokens) : Option Program := do
  let (e,ts) := outer ts
  match ts with
  | ⟨.word "for",_⟩ :: rest => forHead setup e rest
  | ⟨.number 0,_⟩ :: ⟨.comma,_⟩ :: rest => assignment setup e none rest
  | ⟨.word "var",_⟩ :: rest => do
    guard e.isNone
    let (x,⟨.eq,_⟩ :: more) ← variableId rest | none
    assignment (setup ++ [.reserve x]) e (some x) more
  | t@⟨.lb,_⟩ :: rest => assignment setup e none (t :: rest)
  | ts => do
    let (x,⟨.eq,_⟩ :: more) ← variableId ts | none
    assignment setup e (some x) more

-- Remove a brace pair only around var declarations, one assignment
-- and its checks. No lexical environments can escape this restriction.
def splitBlock : Nat → Reader Tokens
  | _, [] => none
  | 0, ⟨.rc,_⟩ :: ts => some ([],ts)
  | depth, t :: ts => do
    let next := if t.lexeme = .lc then depth+1 else if t.lexeme = .rc then depth-1 else depth
    let (inside,tail) ← splitBlock next ts
    return (t :: inside,tail)

def plain : Preparation → Bool
  | .reserve _ | .action (.declare _ false _) => true
  | _ => false

def core (ts : Tokens) : Option Program := do
  let (setup,rest) ← declarations (ts.length+1) ts
  main setup rest

end Decode

def readProgram : Tokens → Option Program
  | ⟨.lc,_⟩ :: ts => do
    let (inside,tail) ← Decode.splitBlock 0 ts
    let p ← Decode.core inside
    guard (p.setup.all Decode.plain && p.pending.isNone)
    let (outer,[]) ← Decode.observations (tail.length+1) tail | none
    return {p with after := p.after ++ outer}
  | ts => Decode.core ts

-- In a generator routine the parser consumes exactly one yield token
-- per pause. Remaining uses of yield in this fragment are identifiers
-- and must not receive credit for a strict-mode Script.
def pauses : List Instruction → Nat
  | [] => 0
  | .pause :: xs => pauses xs + 1
  | _ :: xs => pauses xs

def generatorYields : List Preparation → Nat
  | [] => 0
  | .action (.routine _ fn) :: xs => pauses fn.code + generatorYields xs
  | _ :: xs => generatorYields xs

-- Only a verified assignment from the return method's arguments object
-- admits this spelling in strict code. All other uses remain restricted.
def argumentCaptures : List Preparation → Nat
  | [] => 0
  | .iterator _ _ r :: xs => (if r.capture.isSome then 1 else 0) + argumentCaptures xs
  | _ :: xs => argumentCaptures xs

def ownDecls (xs : List Observation) : List Preparation :=
  xs.filterMap fun obs => match obs with
    | .ownNames dest _ => some (.reserve dest)
    | _ => none

def parse (ts : Tokens) : Option Program := do
  let p ← readProgram ts
  let inner := ownDecls (p.body ++ p.following)
  if p.expected.isSome then guard inner.isEmpty
  let p := {p with setup := p.setup ++ inner ++ ownDecls p.after}
  let restricted := ts.any (fun t => t.lexeme == .word "eval") ||
    (ts.filter (fun t => t.lexeme == .word "arguments")).length != argumentCaptures p.setup ||
    (ts.filter (fun t => t.lexeme == .word "yield")).length != generatorYields p.setup
  -- These Script identifiers must not be confused with the keyword in
  -- a generator or with the arguments object of a throws callback.
  if restricted then guard (p.expected.isNone && p.setup.all Decode.plain)
  return {p with sloppyOnly := restricted}

end JsProof.Test262.Destructuring.Write
