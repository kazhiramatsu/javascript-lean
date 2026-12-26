import Test262AssignInputs

/-! Object.assign with a source proxy over an ordinary one-field or
empty target. These scripts can observe trap counts, missing properties,
handler exceptions and key order through the fixed harness contracts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.ProxyAssignments
open Values

inductive KeyTerm where
  | text (s : Text)
  | symbol
  deriving Repr, Lean.ToExpr

inductive KeyResult where
  | listed (keys : List KeyTerm)
  | stored
  deriving Repr, Lean.ToExpr

inductive KeysTrap where
  | raise
  | result (count : Bool) (keys : KeyResult)
  deriving Repr, Lean.ToExpr

inductive OwnTrap where
  | raise | record | missing
  deriving Repr, Lean.ToExpr

structure Methods where
  keys : Option KeysTrap := none
  own : Option OwnTrap := none
  deriving Repr, Lean.ToExpr

structure Call where
  freshTarget : Bool
  sourceName : String
  deriving Repr, Lean.ToExpr

inductive Use where
  | ignore | store | expect (typeError : Bool)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | target
  | result
  | count
  | startLog
  | keyList (keys : List KeyTerm)
  | proxy (name : String) (entry : Option (Text × Datum)) (traps : Methods)
  | invoke (action : Call) (usage : Use)
  | checkCount (n : Nat)
  | absent (key : Text)
  | identical
  | compare
  deriving Repr, Lean.ToExpr

-- Arrow.lexAll encodes assignment as gt. Keep += indivisible and reject
-- line breaks following return. The base assignment lexer guards throw.
private def boundaries : Source.Tokens → Bool
  | [] => true
  | ⟨.word "return",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | ⟨.sign false,left,_⟩ :: ⟨.gt,right,_⟩ :: rest =>
      decide (left+1 = right) && boundaries rest
  | ⟨.sign false,_,_⟩ :: _ => false
  | _ :: rest => boundaries rest

def lexAll (body : String) : Result Source.Tokens := do
  let ts ← Assignments.lexAll body
  if !boundaries ts then reject "syntax" "invalid return or increment"
  return ts

namespace Parser
open Assignments.Parser

private def item : Reader KeyTerm
  | .word "Symbol" :: .lp :: .rp :: rest => some (.symbol,rest)
  | .text key :: rest => some (.text key,rest)
  | _ => none

private def keyItems : Nat → Reader (List KeyTerm)
  | _, .rb :: tail => some ([],tail)
  | n+1, xs => do
    let (x,rest) ← item xs
    match rest with
    | .rb :: rest => return ([x],rest)
    | .comma :: more => do
      let (tail,rest) ← keyItems n more
      return (x :: tail,rest)
    | _ => none
  | _, _ => none

private def returns : Reader KeyResult
  | .word "return" :: .word "ownKeysResult" :: .semi :: .rc :: xs => some (.stored,xs)
  | .word "return" :: .lb :: xs => do
    let (keys,.semi :: .rc :: rest) ← keyItems xs.length xs | none
    return (.listed keys,rest)
  | _ => none

private def handler (m : Methods) : Reader Methods
  | .word "ownKeys" :: .colon :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    guard m.keys.isNone
    match xs with
    | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .rp :: .semi :: .rc :: rest =>
      return ({m with keys := some .raise},rest)
    | .word "callCount" :: .sign false :: .gt :: .decimal 1 :: .semi :: rest => do
      let (keys,tail) ← returns rest
      return ({m with keys := some (.result true keys)},tail)
    | _ => do
      let (keys,tail) ← returns xs
      return ({m with keys := some (.result false keys)},tail)
  | .word "getOwnPropertyDescriptor" :: .colon :: .word "function" :: .lp :: xs => do
    guard m.own.isNone
    match xs with
    | .rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
        .lp :: .rp :: .semi :: .rc :: rest => return ({m with own := some .raise},rest)
    | .rp :: .lc :: .rc :: rest => return ({m with own := some .missing},rest)
    | .word "_target" :: .comma :: .word "key" :: .rp :: .lc ::
        .word "getOwnKeys" :: .dot :: .word "push" :: .lp :: .word "key" :: .rp ::
        .semi :: .rc :: rest => return ({m with own := some .record},rest)
    | _ => none
  | _ => none

private def handlers : Nat → Methods → Reader Methods
  | _, m, .rc :: xs => some (m,xs)
  | n+1, m, xs => do
    let (next,tail) ← handler m xs
    match tail with
    | .rc :: rest => return (next,rest)
    | .comma :: rest => handlers n next rest
    | _ => none
  | _, _, _ => none

private def proxyName (id : String) : Bool := id == "source" || id == "proxy"

private def proxy (id : String) (xs : Tokens) : Option (Statement × Tokens) := do
  guard (proxyName id)
  let (.base (.object field),.comma :: .lc :: methods) ← input xs | none
  let entry ← match field with
    | none => some none
    | some ⟨.string key,.data (.constant v) true,true,true⟩ =>
      if key = Assignments.ascii "__proto__" then none else some (some (key,v))
    | _ => none
  let (traps,.rp :: .semi :: rest) ← handlers methods.length {} methods | none
  return (.proxy id entry traps,rest)

private def call : Reader Call
  | .word "Object" :: .dot :: .word "assign" :: .lp :: xs => do
    let (fresh,more) ← match xs with
      | .lc :: .rc :: rest => some (true,rest)
      | .word "target" :: rest => some (false,rest)
      | _ => none
    let .comma :: .word id :: .rp :: .semi :: rest := more | none
    guard (proxyName id)
    return (⟨fresh,id⟩,rest)
  | _ => none

private def assertion : Reader Statement
  | .dot :: .word "sameValue" :: .lp :: .word "callCount" :: .comma :: .decimal n :: tail => do
    guard (n ≤ 2^53)
    match tail with
    | .rp :: .semi :: rest | .comma :: .text _ :: .rp :: .semi :: rest => return (.checkCount n,rest)
    | _ => none
  | .dot :: .word "sameValue" :: .lp :: .word "result" :: .comma :: .word "target" ::
      .rp :: .semi :: rest => some (.identical,rest)
  | .lp :: .bang :: .word "Object" :: .dot :: .word "prototype" :: .dot ::
      .word "hasOwnProperty" :: .dot :: .word "call" :: .lp :: .word "target" :: .comma ::
      .text key :: .rp :: .comma :: .text _ :: .rp :: .semi :: rest => some (.absent key,rest)
  | .dot :: .word "throws" :: .lp :: .word error :: .comma :: .word "function" ::
      .lp :: .rp :: .lc :: body => do
    guard (error = "Test262Error" ∨ error = "TypeError")
    let (action,.rc :: .rp :: .semi :: rest) ← call body | none
    return (.invoke action (.expect (error == "TypeError")),rest)
  | .dot :: .word "compareArray" :: .lp :: .word "getOwnKeys" :: .comma ::
      .word "ownKeysResult" :: .rp :: .semi :: rest => some (.compare,rest)
  | _ => none

private def statement : Reader Statement
  | .word "var" :: .word "target" :: .gt :: .lc :: .rc :: .semi :: xs => some (.target,xs)
  | .word "var" :: .word "result" :: .semi :: xs => some (.result,xs)
  | .word "var" :: .word "callCount" :: .gt :: .decimal 0 :: .semi :: xs => some (.count,xs)
  | .word "var" :: .word "getOwnKeys" :: .gt :: .lb :: .rb :: .semi :: xs => some (.startLog,xs)
  | .word "var" :: .word "ownKeysResult" :: .gt :: .lb :: xs => do
    let (keys,.semi :: rest) ← keyItems xs.length xs | none
    return (.keyList keys,rest)
  | .word "var" :: .word id :: .gt :: .word "new" :: .word "Proxy" :: .lp :: xs => proxy id xs
  | .word "assert" :: xs => assertion xs
  | .word "result" :: .gt :: xs => do
    let (action,rest) ← call xs
    return (.invoke action .store,rest)
  | xs => do
    let (action,rest) ← call xs
    return (.invoke action .ignore,rest)

def statements : Nat → Tokens → Option (List Statement)
  | _, [] => some []
  | 0, _ => none
  | n+1, ts => do
    let (s,rest) ← statement ts
    return s :: (← statements n rest)

end Parser

def parse (ts : Source.Tokens) : Option (List Statement) :=
  Parser.statements ts.length (ts.map Source.Token.kind)

end JsProof.Test262.ProxyAssignments
