import ObjectArrayLength
import Test262AssignInputs

/-! Closed Object.assign scripts with direct array targets. Source
literals contain primitive integer constants or undefined. A single
optional final Proxy guard is retained, with its restricted body. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.ArrayAssignments
open Objects Values

inductive Literal where
  | number (negative : Bool) (n : Nat)
  | undef
  deriving Repr, Lean.ToExpr

abbrev Fields := List (Key × Literal)

inductive Input where
  | array (items : List Literal)
  | object (fields : Fields)
  | named (id : String)
  deriving Repr, Lean.ToExpr

inductive Use where
  | declare | store | throws (range : Bool)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | declare (id : String) (v : Input)
  | set (id : String) (k : Key) (v : Literal)
  | lock (k : Key) (writable : Bool)
  | whenProxy
  | proxy (fields : Fields) (keys : List Key)
  | invoke (inputs : List Input) (usage : Use)
  | identical
  | same (id : String) (k : Key) (expected : Literal)
  | compare (id : String) (items : List Literal)
  deriving Repr, Lean.ToExpr

-- The assignment lexer replaces '=' by '>' while preserving byte offsets.
-- Distinct comparisons must use all three contiguous characters of !==.
def boundaries : Source.Tokens → Bool
  | [] => true
  | ⟨.word "return",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | ⟨.bang,i,_⟩ :: ⟨.gt,j,_⟩ :: ⟨.gt,k,_⟩ :: ts =>
    decide (i+1 = j ∧ j+1 = k) && boundaries ts
  | ⟨.bang,_,_⟩ :: _ => false
  | _ :: ts => boundaries ts

def lexAll (body : String) : Result Source.Tokens := do
  let ts ← Assignments.lexAll body
  if !boundaries ts then reject "syntax" "invalid return or strict inequality"
  return ts

theorem lex_stages {body : String} {ts : Source.Tokens}
    (scan : Assignments.lexAll body = .ok ts)
    (lines : boundaries ts = true) : lexAll body = .ok ts := by
  unfold lexAll
  rw [scan]
  simp only [bind, Except.bind, lines]
  rfl

namespace Parser
open Assignments.Parser

private def resultName (id : String) : Bool := id == "result" || id == "target"
private def localName (id : String) : Bool :=
  id == "target" || id == "sparseArraySource" || id == "shortObjectSource"

private def literal : Reader Literal
  | .word "undefined" :: ts => some (.undef,ts)
  | .decimal n :: ts => if n ≤ 2^53 then some (.number false n,ts) else none
  | .sign neg :: .decimal n :: ts => if n ≤ 2^53 then some (.number neg n,ts) else none
  | _ => none

-- Avoid inherited standard names when using a null-prototype projection.
-- With pristine built-ins, neither numeric punctuation nor decimal
-- digits match any Array.prototype or Object.prototype method.
private def keyText (s : Text) : Bool :=
  decide (s = Assignments.ascii "length") ||
    (!s.isEmpty && s.all (fun u => u == 45 || u == 46 || decide (48 ≤ u ∧ u ≤ 57)))

private def key : Reader Key
  | .text units :: ts =>
    if keyText units then some (.string units,ts) else none
  | .decimal n :: ts => if n ≤ 2^53 then some (Assign.indexKey n,ts) else none
  | _ => none

private def stringKey : Reader Key
  | .text units :: ts => if keyText units then some (.string units,ts) else none
  | _ => none

private def field : Reader (Key × Literal)
  | .word "length" :: .colon :: ts => do
    let (v,tail) ← literal ts
    return ((Assign.lengthKey,v),tail)
  | ts => do
    let (k,.colon :: rest) ← key ts | none
    let (v,tail) ← literal rest
    return ((k,v),tail)

private def listed {A : Type} (read : Reader A) (stop : Source.Kind → Bool) :
    Nat → Reader (List A)
  | _, [] | 0, _ => none
  | n+1, x :: ts => do
    if stop x then return ([],ts)
    let (v,y :: rest) ← read (x :: ts) | none
    if stop y then return ([v],rest)
    let .comma := y | none
    let (more,tail) ← listed read stop n rest
    return (v :: more,tail)

private def items {A : Type} (read : Reader A) (ts : Tokens) : Option (List A × Tokens) :=
  listed read (fun | .rb => true | _ => false) ts.length ts

private def fields (ts : Tokens) : Option (Fields × Tokens) := do
  let (pairs,tail) ← listed field (fun | .rc => true | _ => false) ts.length ts
  guard ((pairs.map Prod.fst).eraseDups.length = pairs.length)
  return (pairs,tail)

private def input : Reader Input
  | .lb :: ts => do
    let (vs,tail) ← items literal ts
    guard (vs.length ≤ Arrays.maxLength)
    return (.array vs,tail)
  | .lc :: ts => do
    let (pairs,tail) ← fields ts
    return (.object pairs,tail)
  | .word id :: ts =>
    if localName id || id == "result" || id == "accordionSource" then some (.named id,ts) else none
  | _ => none

private def call : Reader (List Input)
  | .word "Object" :: .dot :: .word "assign" :: .lp :: .word "target" :: .comma :: ts => do
    let (args,.semi :: rest) ← listed input (fun | .rp => true | _ => false) ts.length ts | none
    guard (!args.isEmpty)
    return (args,rest)
  | _ => none

private def proxy : Reader Statement
  | .word "new" :: .word "Proxy" :: .lp :: .lc :: ts => do
    let (ps,.comma :: .lc :: .word "ownKeys" :: .colon :: .word "function" :: .lp ::
      .rp :: .lc :: .word "return" :: .lb :: more) ← fields ts | none
    let (keys,.semi :: .rc :: .rc :: .rp :: .semi :: tail) ← items stringKey more | none
    return (.proxy ps keys,tail)
  | _ => none

private def endAssertion : Tokens → Option Tokens
  | .rp :: .semi :: ts | .comma :: .text _ :: .rp :: .semi :: ts => some ts
  | _ => none

private def assertion : Reader Statement
  | .word "sameValue" :: .lp :: .word "result" :: .comma :: .word "target" :: ts => do
    return (.identical,← endAssertion ts)
  | .word "sameValue" :: .lp :: .word id :: .lb :: ts => do
    guard (resultName id)
    let (k,.rb :: .comma :: more) ← key ts | none
    let (x,tail) ← literal more
    return (.same id k x,← endAssertion tail)
  | .word "compareArray" :: .lp :: .word id :: .comma :: .lb :: ts => do
    guard (resultName id)
    let (vs,tail) ← items literal ts
    guard (vs.length ≤ Arrays.maxLength)
    return (.compare id vs,← endAssertion tail)
  | .word "throws" :: .lp :: .word error :: .comma :: .word "function" :: .lp ::
      .rp :: .lc :: ts => do
    guard (error = "TypeError" ∨ error = "RangeError")
    let (args,.rc :: rest) ← call ts | none
    return (.invoke args (.throws (error == "RangeError")),← endAssertion rest)
  | _ => none

private def statement : Reader Statement
  | .word "var" :: .word "accordionSource" :: .gt :: ts => proxy ts
  | .word "var" :: .word "result" :: .gt :: ts => do
    let (args,tail) ← call ts
    return (.invoke args .declare,tail)
  | .word "result" :: .gt :: ts => do
    let (args,tail) ← call ts
    return (.invoke args .store,tail)
  | .word "var" :: .word id :: .gt :: ts => do
    guard (localName id)
    let (v,.semi :: tail) ← input ts | none
    match v with
    | .named _ => none
    | _ => return (.declare id v,tail)
  | .word id :: .lb :: ts => do
    guard (localName id)
    let (k,.rb :: .gt :: more) ← key ts | none
    let (v,.semi :: tail) ← literal more | none
    return (.set id k v,tail)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word "target" :: .comma :: ts => do
    let (k,.comma :: .lc :: .word attr :: .colon :: .word "false" :: .rc :: .rp ::
      .semi :: tail) ← key ts | none
    guard (attr = "writable" ∨ attr = "configurable")
    return (.lock k (attr == "writable"),tail)
  | .word "assert" :: .dot :: ts => assertion ts
  | _ => none

def statements : Nat → Bool → Tokens → Option (List Statement)
  | _, false, [] | _, true, [.rc] => some []
  | 0, _, _ => none
  | n+1, false, .word "if" :: .lp :: .word "typeof" :: .word "Proxy" :: .bang :: .gt ::
      .gt :: .text text :: .rp :: .lc :: ts => do
    guard (text = Assignments.ascii "undefined")
    return .whenProxy :: (← statements n true ts)
  | n+1, guarded, ts => do
    let (s,tail) ← statement ts
    return s :: (← statements n guarded tail)

end Parser

def parse (ts : Source.Tokens) : Option (List Statement) :=
  Parser.statements ts.length false (ts.map Source.Token.kind)

end JsProof.Test262.ArrayAssignments
