import Test262SwitchMatchCheck
import Test262TryLoopLex

/-!
Only initialized global references and local value are available. The nested suffix retains the assignment after break. Each case list admits one optional default and may contain duplicate selectors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SwitchMatch
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take numberToken booleanToken textToken)
open TryLoop (Reader Stmt)
open Values (Number)
def lex := TryLoop.lex

def natural (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← numberToken ts
  guard (n ≤ 65535)
  pure (n,ts)

def entry (x n : Bool) : Reader Term
  | ⟨.word "undefined",_⟩::ts => some (.literal .undef,ts)
  | ⟨.word "void",_⟩::⟨.number 0,_⟩::ts => some (.literal .undef,ts)
  | ⟨.word "null",_⟩::ts => some (.literal .null,ts)
  | ⟨.word "Infinity",_⟩::ts => some (.literal (.number Number.posInfinity),ts)
  | ⟨.word "NaN",_⟩::ts => some (.literal (.number .nan),ts)
  | ⟨.word "isNaN",_⟩::ts => some (.isNaNFn,ts)
  | ⟨.word "parseInt",_⟩::ts => some (.parseIntFn,ts)
  | ⟨.word "x",_⟩::ts => if x then some (.x,ts) else none
  | ⟨.word "n",_⟩::ts => if n then some (.n,ts) else none
  | ts => do
    if let some (b,tail) := booleanToken ts then pure (.literal (.flag b),tail)
    else if let some (t,tail) := textToken ts then pure (.literal (.text t),tail)
    else
      let (a,tail) ← natural ts
      if let some tail := take [.plus] tail then
        let (b,tail) ← natural tail
        pure (.sum a b,tail)
      else pure (.literal (.number (Number.ofNat a)),tail)

def newNumber (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← natural (← take [.word "new",.word "Number",.lp] ts)
  pure (n,← take [.rp] ts)

def key (x : Bool) (ts : Tokens) : Option (Key × Tokens) := do
  if let some tail := take [.word "isNaN",.lp,.word "value",.rp] ts then
    pure (.isNaN,tail)
  else if let some (n,tail) := newNumber ts then pure (.box n,tail)
  else
    let (a,tail) ← entry x false ts
    pure (.term a,tail)

def op (what : TryLoop.Op) (n : Nat) : Stmt := .simple (.update .i what (Int.ofNat n))

def update (ts : Tokens) : Option (Stmt × Tokens) := do
  let (n,ts) ← natural (← take [.word "result",.addEq] ts)
  let ts ← take [.semi] ts
  if let some tail := take [.word "break",.semi] ts then
    pure (.sequence (op .add n) (.simple .stop),tail)
  else pure (op .add n,ts)

def casesOf {B : Type} (x : Bool) (read : Reader B) :
    Nat → Bool → Reader (List (CaseBlock.Clause Key B))
  | 0,_,_ => none
  | fuel+1,hasDefault,ts => do
    if let some tail := take [.rc] ts then pure ([],tail)
    else
      let (item,tail) ← if let some tail := take [.word "default"] ts then do
          guard (!hasDefault)
          pure (none,tail)
        else do
          let (k,tail) ← key x (← take [.word "case"] ts)
          pure (some k,tail)
      let (b,tail) ← read (← take [.colon] tail)
      let (more,tail) ← casesOf x read fuel (hasDefault || item.isNone) tail
      pure ((item,b)::more,tail)

def head (ts : Tokens) := take [.word "switch",.lp,.word "value",.rp,.lc] ts

def clause (x : Bool) (ts : Tokens) : Option (Body × Tokens) := do
  if let some tail := head ts then
    let (cs,tail) ← casesOf x update 9 false tail
    let (k,tail) ← natural (← take [.word "result",.word "*="] tail)
    let (n,tail) ← natural (← take [.semi,.word "break",.semi,.word "result",.eq] tail)
    let post := Stmt.sequence (op .mul k) (.sequence (.simple .stop) (op .assign n))
    pure (.nested cs post,← take [.semi] tail)
  else
    let (a,tail) ← update ts
    pure (.update a,tail)

end JsProof.Test262.SwitchMatch
