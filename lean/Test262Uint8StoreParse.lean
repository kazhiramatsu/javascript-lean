import Test262Uint8StoreSuite
import Test262BufferSlotsRead

/-!
Closed direct Script grammar. The existing Runtime lexer supplies UTF-16 strings and line boundaries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Store
open JsProof.Values JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open JsProof.Test262.Runtime (Lexeme Tokens)


namespace Read

abbrev Parts := List Lexeme
abbrev Parser (A : Type) := Tokens → Option (A × Tokens)
abbrev take := BufferSlots.Read.take

def str (s : String) := Lexeme.str (BufferSlots.Read.ascii s)

def number : Parser Nat
  | ⟨.number n,_⟩::ts => some (n,ts)
  | _ => none

def octet (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← number ts
  guard (n < 256)
  return (n,ts)

def text : Parser Text
  | ⟨.str s,_⟩::ts => some (s,ts)
  | _ => none

/-- Dense literals admit a single optional trailing comma. -/
def elements (read : Parser A) : Nat → Parser (List A)
  | 0,_ => none
  | _+1,⟨.rb,_⟩::ts => some ([],ts)
  | n+1,ts => do
    let (x,more) ← read ts
    match more with
    | ⟨.comma,_⟩::rest =>
      let (xs,t) ← elements read n rest
      return (x::xs,t)
    | ⟨.rb,_⟩::rest => return ([x],rest)
    | _ => none

def array (read : Parser A) : Parser (List A) := fun ts => do
  let (items,tail) ← elements read (ts.length+1) (← take [.lb] ts)
  guard (items.length < 2^32)
  return (items,tail)

def vector := array octet

def pair : Parser (Text × List Nat) := fun ts => do
  let (s,ts) ← text (← take [.lb] ts)
  let (data,ts) ← vector (← take [.comma] ts)
  return ((s,data),← take [.rb] ts)

def loop (table name : String) : Parts :=
  [.semi,.word table,.dot,.word "forEach",.lp,.word "function",.lp,.word name,.rp,.lc]

def close : Parts := [.rc,.rp,.semi]

def throwsSyntax : Parts := [.word "assert",.dot,.word "throws",.lp,
  .word "SyntaxError",.comma,.word "function",.lp,.rp,.lc]

def allocate : Parts := [.word "new",.word "Uint8Array",.lp]

def bind (name : String) : Parts := [.word "var",.word name,.eq]

def asserts (member : String) : Parts := [.word "assert",.dot,.word member,.lp]

def same := asserts "sameValue"
def compare := asserts "compareArray"

def newTarget (name : String) : Parser (List Nat) := fun ts => do
  let (v,tail) ← vector (← take (bind name ++ allocate) ts)
  return (v,← take [.rp,.semi] tail)

def expected (name : String) : Parser (List Nat) := fun ts => do
  let (data,tail) ← vector (← take (compare ++ [.word name,.comma]) ts)
  return (data,← take [.rp,.semi] tail)

def count (member : String) : Parser Nat := fun ts => do
  let (n,tail) ← number (← take (same ++ [.word "result",.dot,.word member,.comma]) ts)
  return (n,← take [.rp,.semi] tail)

def counts : Parser Report := fun ts => do
  let (read,tail) ← count "read" ts
  let (written,tail) ← count "written" tail
  return (⟨read,written⟩,tail)

/-- Used only when the next required token is a closing brace, the
identifier 'assert' or a fresh declaration. Other continuations cannot
be reinterpreted as a fresh statement. -/
def endStmt : Tokens → Option Tokens
  | ⟨.semi,_⟩::ts => some ts
  | ⟨.rc,line⟩::ts => some (⟨.rc,line⟩::ts)
  | ⟨.word "assert",true⟩::ts => some (⟨.word "assert",true⟩::ts)
  | ⟨.word "var",true⟩::ts => some (⟨.word "var",true⟩::ts)
  | _ => none

def many (f : Parser A) : Nat → Parser (List A)
  | _,[] => some ([],[])
  | 0,_ => none
  | n+1,ts => do
    let (x,more) ← f ts
    let (xs,t) ← many f n more
    return (x::xs,t)

def finish (f : Parser A) (ts : Tokens) : Option A := do
  let (xs,[]) ← f ts | none
  return xs

def all (f : Parser A) (ts : Tokens) :=
  finish (many f (ts.length+1)) ts

end Read

end JsProof.Test262.Uint8Store
