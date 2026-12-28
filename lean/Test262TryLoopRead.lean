import Test262TryLoopLex

/-!
Complete Scripts with blocks, try, catch, finally, counted loops and conditional throws. Break and continue are admitted only inside a loop. A semicolon, right brace, Script end or suitable line break must separate successive expressions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryLoop
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take finish tight)
open ForOf (smallNumber)

def binding (ts : Tokens) : Option (Stmt × Tokens) := do
  let (k,ts) ← slot ts
  let (v,ts) ← integer (← take [.eq] ts)
  pure (.simple (.declare k v),ts)

def variables (ts : Tokens) : Option (Stmt × Tokens) := do
  let (x,ts) ← binding (← take [.word "var"] ts)
  if let some tail := take [.comma] ts then
    let (y,tail) ← binding tail
    pure (.sequence x y,← finish tail)
  else pure (x,← finish ts)

def postfixInc (ts : Tokens) : Option (Slot × Tokens) := do
  let (k,ts) ← slot ts
  pure (k,← take [.increment] (← tight ts))

def operator : Reader Op
  | ⟨.eq,_⟩::ts => some (.assign,ts)
  | ⟨.addEq,_⟩::ts => some (.add,ts)
  | ⟨.word "-=",_⟩::ts => some (.sub,ts)
  | ⟨.word "*=",_⟩::ts => some (.mul,ts)
  | _ => none

def mutation (ts : Tokens) : Option (Stmt × Tokens) := do
  if let some (k,tail) := postfixInc ts then pure (.simple (.update k .inc 1),← finish tail)
  else if let some tail := unbound ts then pure (.simple .unbound,← finish tail)
  else
    let (k,ts) ← slot ts
    let (op,ts) ← operator ts
    if let some tail := unbound ts then
      guard (op = .assign)
      pure (.simple .unbound,← finish tail)
    else
      let (v,ts) ← integer ts
      pure (.simple (.update k op v),← finish ts)

abbrev ReadStmt := Bool → Reader Stmt

def list (one : Reader Stmt) : Nat → Reader Stmt
  | 0,_ => none
  | _+1,[] => some (.simple .empty,[])
  | _+1,⟨.rc,b⟩::ts => some (.simple .empty,⟨.rc,b⟩::ts)
  | n+1,ts => do
    let (x,tail) ← one ts
    let (xs,rest) ← list one n tail
    pure (.sequence x xs,rest)

def block (one : Reader Stmt) (ts : Tokens) : Option (Stmt × Tokens) := do
  let (items,ts) ← list one 48 (← take [.lc] ts)
  pure (items,← take [.rc] ts)

def testIf (one : Reader Stmt) (ts : Tokens) : Option (Stmt × Tokens) := do
  let (r,ts) ← reference (← take [.word "if",.lp] ts)
  let (op,ts) ← relation ts
  let (v,ts) ← literal ts
  let ts ← take [.rp] ts
  let (yes,ts) ← block one ts <|> throwing ts
  pure (.branch r op v yes,ts)

def catcher (one : Reader Stmt) (ts : Tokens) : Option (Catch × Stmt × Tokens) := do
  if let some tail := take [.word "catch",.lp] ts then
    let (p,tail) ← name tail
    let k ← localParameter p
    let (c,tail) ← block one (← take [.rp] tail)
    pure (.clause (some k),c,tail)
  else if let some tail := take [.word "catch"] ts then
    let (c,tail) ← block one tail
    pure (.clause none,c,tail)
  else pure (.absent,.simple .empty,ts)

def protectedBlock (one : Reader Stmt) (ts : Tokens) : Option (Stmt × Tokens) := do
  let (x,ts) ← block one (← take [.word "try"] ts)
  let (k,c,ts) ← catcher one ts
  if let some tail := take [.word "finally"] ts then
    let (f,tail) ← block one tail
    pure (.protect x k c true f,tail)
  else
    let .clause _ := k | none
    pure (.protect x k c false (.simple .empty),ts)

def less (ts : Tokens) : Option ((Slot × Int) × Tokens) := do
  let (k,ts) ← slot ts
  let (n,ts) ← integer (← take [.word "<"] ts)
  pure ((k,n),ts)

def whileHead (ts : Tokens) : Option ((Slot × Int) × Tokens) := do
  let (h,ts) ← less (← take [.word "while",.lp] ts)
  pure (h,← take [.rp] ts)

def iteration (one : Reader Stmt) (ts : Tokens) : Option (Stmt × Tokens) := do
  if let some tail := take [.word "do"] ts then
    let (x,tail) ← block one tail
    let ((k,n),tail) ← whileHead tail
    pure (.cycle false k n none x,← take [.semi] tail)
  else if let some ((k,n),tail) := whileHead ts then
    let (x,tail) ← block one tail
    pure (.cycle true k n none x,tail)
  else
    let (init,ts) ← binding (← take [.word "for",.lp,.word "var"] ts)
    let ((key,n),ts) ← less (← take [.semi] ts)
    let ts ← take [.semi] ts
    let (update,ts) := match postfixInc ts with
      | some (name,tail) => (some name,tail)
      | none => (none,ts)
    let (x,ts) ← block one (← take [.rp] ts)
    pure (.sequence init (.cycle true key n update x),ts)

def read : Nat → ReadStmt
  | 0,_,_ => none
  | n+1,within,ts => do
    let first::_ := ts | none
    let inner := read n within
    match first.lexeme with
    | .semi => pure (.simple .empty,← take [.semi] ts)
    | .word "var" => variables ts
    | .word "throw" => throwing ts
    | .word "try" => protectedBlock inner ts
    | .word "if" => testIf inner ts
    | .word "while" | .word "do" | .word "for" => iteration (read n true) ts
    | .word "break" =>
      guard within
      pure (.simple .stop,← take [.word "break",.semi] ts)
    | .word "continue" =>
      guard within
      pure (.simple .next,← take [.word "continue",.semi] ts)
    | _ => mutation ts

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← list (read 9 false) 48 ts | none
  pure p

end JsProof.Test262.TryLoop
