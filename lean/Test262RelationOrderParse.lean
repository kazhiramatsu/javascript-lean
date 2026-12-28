import Test262RelationOrderRead

/-!
The accepted source is a complete statement list with a final conditional or try/catch. Every failure block is an explicit Test262Error. Catch parameters must be local, the error class is selected by the source, and any unconsumed suffix is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationOrder
open Values (Text Datum Number)
open ComputedReserved.Read (take)

namespace Read
def diagnostic (ts : Tokens) : Option Tokens :=
  take [.word "e"] ts <|>
  (do
    let (_,t) ← localId ts
    let (name,t) ← word (← take [.dot] t)
    if name = "hasOwnProperty" then
      take [.lp,.str (units "phylum"),.rp] t
    else
      guard (name = "hole" ∨ name = "notexist")
      pure t) <|>
  (do let (_,t) ← relation ts; pure t)

def failure (ts : Tokens) : Option Tokens := do
  let t ← take [.word "throw"] ts
  noLine t
  let (_,t) ← string (← take [.word "new",.word "Test262Error",.lp] t)
  match t with
  | .standard ⟨.plus,_⟩::t => do
    let t ← diagnostic (← take [.lp] t)
    take [.rp,.rp,.semi] t
  | _ => take [.rp,.semi] t

def conditional (ts : Tokens) : Option (Statement × Tokens) := do
  let (expr,t) ← condition (← take [.word "if",.lp] ts)
  let t ← failure (← take [.rp,.lc] t)
  pure (.test expr,← take [.rc] t)

def errorCase (ts : Tokens) : Option (Caught × Tokens) := do
  let (neg,t) := match ts with
    | .standard ⟨.bang,_⟩::t => (true,t)
    | _ => (false,ts)
  let (paren,t) := match t with
    | .standard ⟨.lp,_⟩::t => (true,t)
    | _ => (false,t)
  guard (!neg || paren)
  let (kind,t) ← word (← take [.word "e",.word "instanceof"] t)
  guard (kind = "TypeError" ∨ kind = "ReferenceError")
  let t ← if paren then take [.rp] t else some t
  let t ← if neg then some t else do take [.word "true"] (← notEqual t)
  let t ← failure (← take [.rp,.lc] t)
  pure (.error kind,← take [.rc] t)

def stringCase (ts : Tokens) : Option (Caught × Tokens) := do
  let (wrong,t) ← string (← take [.word "e",.same] ts)
  let t ← failure (← take [.rp,.lc] t)
  let t ← take [.rc,.word "else",.lc,.word "if",.lp,.word "e"] t
  let (right,t) ← string (← notEqual t)
  let t ← failure (← take [.rp,.lc] t)
  pure (.string wrong right,← take [.rc,.rc] t)

def attempt (ts : Tokens) : Option (Statement × Tokens) := do
  let t ← take [.word "try",.lc] ts
  match t with
  | .standard ⟨.lc,_⟩::_ | .standard ⟨.word "function",_⟩::_ => none
  | _ => pure ()
  let (b,t) ← relation t
  let t ← failure (← take [.semi] t)
  let t ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp] t
  let (c,t) ← errorCase t <|> stringCase t
  pure (.attempt b c,← take [.rc] t)

def assignment (ts : Tokens) : Option (Statement × Tokens) := do
  let (id,t) ← localId ts
  let (field,t) ← match t with
    | .standard ⟨.dot,_⟩::t => word t
    | .standard ⟨.lb,_⟩::.standard ⟨.str k,_⟩::t => do
      let k ← display k
      pure (k,← take [.rb] t)
    | _ => none
  guard (["hole","true","Infinity","undefined","null","prototype"].contains field)
  let (v,t) ← atom (← take [.eq] t)
  if field = "prototype" then
    guard (id = "Robin" ∧ v = .name "__proto")
  pure (.put id field v,← take [.semi] t)

def declaration (ts : Tokens) : Option (Statement × Tokens) := do
  let (id,t) ← localId (← take [.word "var"] ts)
  match t with
  | .standard ⟨.semi,_⟩::t => pure (.declare id none,t)
  | _ =>
    let (init,t) ← atom (← take [.eq] t)
    pure (.declare id (some init),← take [.semi] t)

def functionDecl (ts : Tokens) : Option (Statement × Tokens) := do
  let (id,t) ← localId (← take [.word "function"] ts)
  let (b,t) ← body t
  pure (.function id b,← take [.semi] t)

def statement (ts : Tokens) : Option (Statement × Tokens) :=
  match ts with
  | .standard ⟨.word "if",_⟩::_ => conditional ts
  | .standard ⟨.word "try",_⟩::_ => attempt ts
  | .standard ⟨.word "var",_⟩::_ => declaration ts
  | .standard ⟨.word "function",_⟩::_ => functionDecl ts
  | t => assignment t

def statements : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (st,t) ← statement t
    pure (st::(← statements n t))

def probe : Statement → Bool
  | .test _ | .attempt .. => true
  | _ => false

end Read

def parse (ts : Tokens) : Option Program := do
  let program ← Read.statements 24 ts
  guard (Read.probe (← program.getLast?))
  pure program

end JsProof.Test262.RelationOrder
