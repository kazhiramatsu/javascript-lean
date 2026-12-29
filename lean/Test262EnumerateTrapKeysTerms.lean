import Test262EnumerateTrapKeysRun
import Test262ProtoRealmTerms

/-! Keep contiguous rest punctuation and restricted line boundaries.
All callback output labels come from push statements in the script. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.EnumerateTrapKeys
open Values Objects
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take word Reader)

def piece (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | '.', '.' :: '.' :: more => some (.symbol (.word "..."),more)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (p,more) ← piece line c cs
    let tail ← scan n p.after more
    return p.emit line tail

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) true (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported recorded trap token"

def name (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← ProtoRealm.Read.name t
  guard (!(["args","name","Object","Proxy","Symbol","assert","arguments","eval"].contains x))
  return (x,t)

def binding (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← name (← take [.word "let"] t)
  return (x,← take [.eq] t)

def yes : Reader Bool
  | ⟨.word "true",_⟩ :: ts => some (true,ts)
  | ⟨.word "false",_⟩ :: ts => some (false,ts)
  | _ => none

def str : Reader Text
  | ⟨.str s,_⟩ :: ts => some (s,ts)
  | _ => none

def natural : Reader Nat
  | ⟨.number n,_⟩ :: ts => if n ≤ 9007199254740991 then some (n,ts) else none
  | _ => none

def sameLine : Tokens → Option Tokens
  | t :: ts => if t.line then none else some (t :: ts)
  | [] => none

def pushed (log : String) (rest : Bool) (ts : Tokens) : Option (Text × Tokens) := do
  let (label,t) ← str (← take [.word log,.dot,.word "push",.lp,.lc,.word "name",.colon] ts)
  let t ← take [.comma,.word "receiver",.colon,.word "this"] t
  let t ← if rest then take [.comma,.word "args"] t else some t
  return (label,← take [.rc,.rp,.semi] t)

def accessor (log : String) (ts : Tokens) : Option (Text × Tokens) := do
  let (label,t) ← pushed log false (← take [.lp,.rp,.lc] ts)
  return (label,← sameLine (← take [.word "return"] t))

def result (sym : String) : Reader Key
  | ⟨.word x,_⟩ :: t => if x == sym then some (.symbol 0,t) else none
  | ⟨.str s,_⟩ :: t => some (.string s,t)
  | _ => none

def indices (log sym : String) : Nat → Nat → Reader (List (Text × Key))
  | 0,_,ts => some ([],ts)
  | n+1,i,ts => do
    let (label,t) ← accessor log (← take [.comma,.word "get",.number i] ts)
    let (k,t) ← result sym t
    let (xs,t) ← indices log sym n (i+1) (← take [.semi,.rc] t)
    return ((label,k) :: xs,t)

def listLiteral (log sym : String) (ts : Tokens) : Option ((Text × List (Text × Key)) × Tokens) := do
  let (label,t) ← accessor log (← take [.lc,.word "get",.word "length"] ts)
  let (n,t) ← natural t
  guard (decide (n ≤ 32))
  let (xs,t) ← indices log sym n 0 (← take [.semi,.rc] t)
  return ((label,xs),← take [.rc,.semi] t)

def prop (sym : String) : Reader Key
  | ⟨.str s,_⟩ :: t => if s == Assignments.ascii "__proto__" then none else some (.string s,t)
  | ts => do return (.symbol 0,← take [.lb,.word sym,.rb] ts)

def field (sym : String) (ts : Tokens) : Option (Field × Tokens) := do
  let (k,t) ← prop sym ts
  let (e,t) ← yes (← take [.colon,.lc,.word "enumerable",.colon] t)
  let (c,t) ← yes (← take [.comma,.word "configurable",.colon] t)
  let (n,t) ← natural (← take [.comma,.word "value",.colon] t)
  return (⟨k,n,e,c⟩,← take [.rc] t)

def fields (sym : String) : Nat → Reader (List Field)
  | 0,_ => none
  | n+1,ts => do
    let (d,t) ← field sym ts
    match t with
    | ⟨.rc,_⟩ :: rest => return ([d],rest)
    | ⟨.comma,_⟩ :: rest =>
      let (ds,t) ← fields sym n rest
      guard (!(ds.any fun old => decide (old.name = d.name)))
      return (d :: ds,t)
    | _ => none

def descriptorLiteral (sym : String) (ts : Tokens) : Option (List Field × Tokens) := do
  let t ← take [.lc] ts
  match t with
  | ⟨.rc,_⟩ :: more => return ([],more)
  | _ => fields sym 32 t

def arrow (log : String) (method : String) (desc : Bool) (ts : Tokens) : Option (Route × Tokens) := do
  let (getter,t) ← accessor log (← take [.word "get",.word method] ts)
  let t ← sameLine (← take [.lp,.word "...",.word "args",.rp] t)
  let (label,t) ← pushed log true (← take [.arrow,.lc] t)
  let t ← if desc then take [.word "const",.word "name",.eq,.word "args",.lb,.number 1,.rb,.semi] t
          else some t
  return (⟨getter,label⟩,← sameLine (← take [.word "return"] t))

end JsProof.Test262.EnumerateTrapKeys
