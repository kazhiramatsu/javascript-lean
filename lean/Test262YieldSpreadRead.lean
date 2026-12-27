import Test262YieldSpreadSyntax

/-!
The spread ellipsis is a single token. Only an uninterrupted yield chain contributes relay suspensions. Terminal semicolons may be inserted only at EOF or before a fresh statement that cannot continue the previous expression.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldSpread
open Values Objects

namespace Read

def eat : List Kind → Tokens → Option Tokens
  | [],ts => some ts
  | k :: ks,t :: ts => if k == t.lexeme then eat ks ts else none
  | _,_ => none

def name : Reader String
  | ⟨.word x,_⟩ :: ts => if Realm.scriptIdentifier x then some (x,ts) else none
  | _ => none

def member (ts : Tokens) : Option (String × Tokens) := do
  let (x,ts) ← name ts
  guard (x != "prototype" && x != "length" && x != "name" && x != "caller")
  return (x,ts)

def hidden : Reader String
  | ⟨.word x,_⟩ :: ts => do
    let '#' :: cs := bytes x | none
    let label := String.ofList cs
    guard (Realm.scriptIdentifier label)
    return (label,ts)
  | _ => none

def primitive : Reader Datum
  | ⟨.word "undefined",_⟩ :: ts => some (.undef,ts)
  | ⟨.word "null",_⟩ :: ts => some (.null,ts)
  | ⟨.word "true",_⟩ :: ts => some (.flag true,ts)
  | ⟨.word "false",_⟩ :: ts => some (.flag false,ts)
  | ⟨.number n,_⟩ :: ts => some (.number (.ofNat n),ts)
  | ⟨.minus,_⟩ :: ⟨.number n,_⟩ :: ts => some (.number (Number.ofNat n).negate,ts)
  | ⟨.str s,_⟩ :: ts => some (.text s,ts)
  | _ => none

def semi : Tokens → Option Tokens
  | [] => some []
  | ⟨.semi,_⟩ :: ts => some ts
  | t@⟨.word x,true⟩ :: ts =>
    if x == "assert" || x == "var" || x == "const" then some (t :: ts) else none
  | _ => none

def separated (read : Reader α) (endMark : Kind) : Nat → Reader (List α)
  | 0,_ => none
  | n+1,ts => do
    if let some tail := eat [endMark] ts then return ([],tail)
    let (x,tail) ← read ts
    if let some rest := eat [endMark] tail then return ([x],rest)
    let (xs,rest) ← separated read endMark n (← eat [.comma] tail)
    return (x :: xs,rest)

def array (ts : Tokens) : Option (List Datum × Tokens) := do
  separated primitive .rb 17 (← eat [.lb] ts)

def entry (ts : Tokens) : Option ((String × Datum) × Tokens) := do
  let (k,ts) ← name ts
  let (v,ts) ← primitive (← eat [.colon] ts)
  return ((k,v),ts)

def relays : Nat → Reader Nat
  | 0,_ => none
  | n+1,⟨.word "yield",false⟩ :: ts => do
    let (steps,ts) ← relays n ts
    return (steps+1,ts)
  | _+1,ts => some (0,ts)

def spread (ts : Tokens) : Option (Nat × Tokens) := do
  relays 9 (← eat [.word "...",.word "yield"] ts)

def piece (ts : Tokens) : Option (Piece × Tokens) := do
  if let some (n,tail) := spread ts then return (.spread n,tail)
  let ((x,v),tail) ← entry ts
  return (.field x v,tail)

def literal : Reader Literal
  | ⟨.lb,false⟩ :: ts => do
    let (n,ts) ← spread ts
    return (.array n,← eat [.rb] ts)
  | ⟨.lc,false⟩ :: ts => do
    let (ps,ts) ← separated piece .rc 17 ts
    guard (ps.any fun p => match p with | .spread _ => true | _ => false)
    return (.object ps,ts)
  | _ => none

def body (ts : Tokens) : Option (Body × Tokens) := do
  let (counter,ts) ← name (← eat [.lp,.rp,.lc] ts)
  let ⟨.addEq,_⟩ :: ⟨.number n,_⟩ :: ts := ts | none
  let (expression,ts) ← literal (← eat [.semi,.word "yield"] ts)
  return (⟨counter,n,expression⟩,← eat [.semi,.rc] ts)

def setup (ts : Tokens) : Option (Setup × Tokens) := do
  let (x,ts) ← name (← eat [.word "var"] ts)
  let ts ← eat [.eq] ts
  if let ⟨.number start,_⟩ :: rest := ts then
    return (⟨none,none,x,start⟩,← semi rest)
  let (values,ts) ← array ts
  let (y,ts) ← name (← eat [.word "var"] (← semi ts))
  let (reserved,counter,ts) ← if let some tail := eat [.semi] ts then do
    let (z,rest) ← name (← eat [.word "var"] tail)
    pure (some y,z,rest)
  else pure (none,y,ts)
  let ⟨.eq,_⟩ :: ⟨.number start,_⟩ :: rest := ts | none
  return (⟨some (x,values),reserved,counter,start⟩,← semi rest)

def getter (isStatic : Bool) (label : String) (ts : Tokens) : Option (String × Tokens) := do
  let ts ← if isStatic then eat [.word "static"] ts else some ts
  let (prop,ts) ← member (← eat [.word "get"] ts)
  let ts ← eat [.lp,.rp,.lc,.word "return"] ts
  let ⟨.word "this",false⟩ :: ts := ts | none
  return (prop,← eat [.dot,.word ("#" ++ label),.semi,.rc] ts)

def closeClass (expression : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← eat [.rc] ts
  if expression then semi ts else pure ts

def classBody (cls : String) (expression : Bool) (ts : Tokens) : Option (Definition × Tokens) := do
  let ts ← eat [.lc] ts
  let (isStatic,ts) := match eat [.word "static"] ts with
    | some tail => (true,tail)
    | none => (false,ts)
  let ts ← eat [.star] ts
  if let some (label,ts) := hidden ts then
    let (code,ts) ← body ts
    let (key,ts) ← getter isStatic label ts
    let ts ← closeClass expression ts
    let owner : ClassHome := ⟨cls,expression,isStatic,key⟩
    if isStatic then return (⟨.hidden owner label none,code⟩,ts)
    let (target,ts) ← name (← eat [.word "const"] ts)
    let ts ← eat [.eq,.word "new",.word cls,.lp,.rp] ts
    return (⟨.hidden owner label (some target),code⟩,← semi ts)
  let (key,ts) ← member ts
  let (code,ts) ← body ts
  let ts ← closeClass expression ts
  let (alias,ts) ← name (← eat [.word "var"] ts)
  let ts ← eat [.eq,.word cls,.dot] ts
  let ts ← if isStatic then some ts else eat [.word "prototype",.dot] ts
  let ts ← eat [.word key] ts
  return (⟨.extracted ⟨cls,expression,isStatic,key⟩ alias,code⟩,← semi ts)

def definition (ts : Tokens) : Option (Definition × Tokens) := do
  if let some tail := eat [.word "function",.star] ts then
    let (fn,tail) ← name tail
    let (b,tail) ← body tail
    return (⟨.plain fn .declaration,b⟩,tail)
  if let some tail := eat [.word "class"] ts then
    let (cls,tail) ← name tail
    return ← classBody cls false tail
  let (fn,ts) ← name (← eat [.word "var"] ts)
  let ts ← eat [.eq] ts
  if let some tail := eat [.word "class"] ts then return ← classBody fn true tail
  if let some tail := eat [.lc,.star] ts then
    let (key,tail) ← member tail
    let (b,tail) ← body tail
    return (⟨.plain fn (.method key),b⟩,← semi (← eat [.rc,.dot,.word key] tail))
  let ts ← eat [.word "function",.star] ts
  let (self,ts) := match name ts with
    | some (x,tail) => (some x,tail)
    | none => (none,ts)
  let (b,ts) ← body ts
  guard (self != some b.counter)
  return (⟨.plain fn (.expression self),b⟩,← semi ts)

end Read
end JsProof.Test262.YieldSpread
