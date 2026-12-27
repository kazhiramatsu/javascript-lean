import Test262YieldDriver

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.Yielding
open Write

/-!
Two syntactic forms introduce a generator, either a declaration followed
by a call or a parenthesized generator expression. Its handle is used
only to issue the first next and one continuation request. Restricting
its occurrences prevents other uses, aliasing or reentrant calls.
-/
open Destructuring.Read
open Write.Decode
namespace Read

def occurrences (x : String) (ts : Tokens) : Nat :=
  (ts.filter fun t => t.lexeme == .word x).length

def onlyYield (ts : Tokens) (rest : Tokens) : Bool :=
  occurrences "yield" ts == 1 && occurrences "yield" rest == 0

def assignmentBody (ts : Tokens) : Option Body := do
  let (lhs,rest) ← variableId ts
  let ts ← take [.semi,.word "var"] rest
  let (src,tail) ← variableId ts
  guard (lhs != src)
  let (input,tail) ← value (← take [.eq] tail)
  let body ← take [.semi,.word lhs,.eq] tail
  let ((target,_),tail) ← targetPattern body
  guard (onlyYield body tail)
  let rest ← take [.eq,.word src,.semi] tail
  let (after,[]) ← observations (rest.length+1) rest | none
  guard (ownDecls after).isEmpty
  return ⟨.assignment lhs src,input,target,[],after⟩

def loopBody (ts : Tokens) : Option Body := do
  let (counter,tail) ← variableId ts
  let body ← take [.eq,.number 0,.semi,.word "for",.lp] tail
  let ((target,_),tail) ← targetPattern body
  guard (onlyYield body tail)
  let (input,more) ← value (← take [.word "of"] tail)
  let rest ← take [.rp,.lc] more
  let (inside,⟨.rc,_⟩ :: rest) ← observations (rest.length+1) rest | none
  let (after,[]) ← observations (rest.length+1) rest | none
  guard (ownDecls (inside ++ after)).isEmpty
  return ⟨.loop counter,input,target,inside,after⟩

def body (ts : Tokens) : Option (Body × Tokens) := do
  let (inside,rest) ← splitBlock 0 (← take [.lp,.rp,.lc] ts)
  let ⟨.word "var",_⟩ :: code := inside | none
  let b ← assignmentBody code <|> loopBody code
  return (b,rest)

def destination (ts : Tokens) : Option ((String × Bool) × Tokens) := do
  let decl := take [.word "var"] ts
  let (x,⟨.eq,_⟩ :: rest) ← variableId (decl.getD ts) | none
  return ((x,decl.isSome),rest)

structure Creation where
  name : Option String
  storage : String
  declare : Bool
  program : Body

def named (ts : Tokens) : Option (Creation × Tokens) := do
  let (name,tail) ← variableId (← take [.word "function",.star] ts)
  let (b,rest) ← body tail
  let ((store,declare),rest) ← destination (optSemi rest)
  let rest ← take [.word name,.lp,.rp,.semi] rest
  return (⟨some name,store,declare,b⟩,rest)

def immediate (ts : Tokens) : Option (Creation × Tokens) := do
  let ((store,declare),tail) ← destination ts
  let (b,rest) ← body (← take [.lp,.word "function",.star] tail)
  let rest ← take [.rp,.lp,.rp,.semi] rest <|> take [.lp,.rp,.rp,.semi] rest
  return (⟨none,store,declare,b⟩,rest)

def first (iter : String) (ts : Tokens) : Option (Option String × Tokens) := do
  if let some ((x,false),tail) := destination ts then
    return (some x,← take [.word iter,.dot,.word "next",.lp,.rp,.semi] tail)
  return (none,← take [.word iter,.dot,.word "next",.lp,.rp,.semi] ts)

def outcome : Reader Observation
  | ⟨.word "assert",_⟩ :: ⟨.lp,_⟩ :: ⟨.word x,_⟩ :: ⟨.dot,_⟩ :: ⟨.word "done",_⟩ :: ts => do
    guard (variableName x)
    return (.basic (.compare true (.read x) (some (.name "done")) (.const (.flag true))),
      ← finishCall ts)
  | ts => check ts

def outcomes : Nat → Reader (List Observation)
  | 0, _ => none
  | _+1, [] => some ([],[])
  | n+1, ts => do
    let (x,rest) ← outcome ts
    let (xs,tail) ← outcomes n rest
    return (x :: xs,tail)

def second (iter : String) (ts : Tokens) : Option (Request × Tokens) := do
  let ⟨.word method,_⟩ :: ⟨.lp,_⟩ :: rest ← take [.word iter,.dot] ts | none
  let (v,rest) := (literal rest).getD (.undef,rest)
  let tail ← take [.rp,.semi] rest
  match method with
  | "return" => return (.leave v,tail)
  | "next" => return (.next v,tail)
  | _ => none

def bare (x : String) : Preparation → Bool
  | .reserve y => x == y
  | _ => false

def supported : Preparation → Bool
  | .reserve _ | .iterator .. | .action (.declare _ false _) | .action (.iterator ..)
  | .action (.routine ..) => true
  | _ => false

end Read

end JsProof.Test262.Destructuring.Yielding
