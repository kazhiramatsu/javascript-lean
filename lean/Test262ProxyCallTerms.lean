import Test262ProxyCallSyntax

/-!
Read a small Script dialect with distinct names, explicit declarations,
own data reads, symbol and numeric keys, and exact assertion operands.
No user initializer may shadow the optional harness helper.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCall
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def indexKey (n : Nat) : Key :=
  .string ((Nat.toDigits 10 n).map Char.toNat)

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine literal)

def allowed (x : String) : Bool := x != "allowProxyTraps" && x != "isConstructor"

def name (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← ProtoRealm.Read.name t
  guard (allowed x)
  return (x,t)

def init (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← name (← take [.word "var"] t)
  return (x,← take [.eq] t)

def keyExpr : Reader Link
  | ⟨.str s,_⟩::ts => some (.fixed (.string s),ts)
  | ⟨.number n,_⟩::ts => some (.fixed (indexKey n),ts)
  | ts => do
    let (x,t) ← name ts
    return (.computed x,t)

def member (ts : Tokens) : Option (Link × Tokens) := do
  if let some t := take [.dot] ts then
    let (x,t) ← word t
    return (.fixed (key x),t)
  let (k,t) ← keyExpr (← take [.lb] ts)
  return (k,← take [.rb] t)

def term (ts : Tokens) : Option (Term × Tokens) := do
  if let some (v,t) := literal ts then return (.value v,t)
  if let some t := take [.word "this"] ts then return (.self,t)
  if let some t := take [.word "Object",.dot,.word "keys",.lp] ts then
    let (x,t) ← name t
    return (.count x,← take [.rp,.dot,.word "length"] t)
  let (x,t) ← name ts
  if let some (.fixed k,rest) := member t then return (.own x k,rest)
  return (.binding x,t)

def terms (stop : Runtime.Lexeme) : Nat → Reader (List Term)
  | 0,_ => none
  | fuel+1,ts => do
    if let some t := take [stop] ts then return ([],t)
    let (v,t) ← term ts
    if let some rest := take [stop] t then return ([v],rest)
    let (vs,t) ← terms stop fuel (← take [.comma] t)
    return (v::vs,t)

def assertionEnd : Tokens → Option Tokens
  | ⟨.comma,_⟩::⟨.str _,_⟩::t => take [.rp,.semi] t
  | t => take [.rp,.semi] t

def sameEnd (t : Tokens) : Option (Term × Tokens) := do
  let (b,t) ← term (← take [.comma] t)
  return (b,← assertionEnd t)

def assertion (ts : Tokens) : Option (Expect × Tokens) := do
  let t ← take [.word "assert"] ts
  if let some rest := take [.lp] t then
    let (v,t) ← term rest
    return (.truth v,← assertionEnd t)
  let (a,t) ← term (← take [.dot,.word "sameValue",.lp] t)
  let (b,t) ← sameEnd t
  return (.same a b,t)

def cells : Nat → Reader (List String)
  | 0,_ => none
  | fuel+1,ts => do
    let (x,t) ← name ts
    if let some rest := take [.semi] t then return ([x],rest)
    let (xs,t) ← cells fuel (← take [.comma] t)
    return (x::xs,t)

def scalarIntro (x : String) (t : Tokens) : Option (Intro × Tokens) := do
  if let some tail := take [.word "Object",.dot,.word "create",.lp] t then
    let (y,t) ← name tail
    return (.child x y,← take [.rp,.semi] t)
  if let some tail := take [.word "Symbol",.lp] t then
    let rest := match tail with | ⟨.str _,_⟩::ts => ts | _ => tail
    return (.symbol x,← take [.rp,.semi] rest)
  if let some tail := take [.lb] t then
    if let some rest := take [.rb,.semi] tail then return (.array x 0 [],rest)
    let (v,t) ← literal tail
    return (.array x 1 [v],← take [.rb,.semi] t)
  if let some tail := take [.word "new",.word "Array",.lp] t then
    let ⟨.number n,_⟩ :: rest := tail | none
    guard (n < 4294967296)
    return (.array x n [],← take [.rp,.semi] rest)
  let (v,t) ← literal t
  return (.scalar x v,← take [.semi] t)

def introStmt (ts : Tokens) : Option (Intro × Tokens) := do
  if let some ((x,obj),t) := ProxyOrigin.Read.varTarget ts then
    guard (allowed x)
    return (.fresh x obj,t)
  if let some (x,t) := init ts then return ← scalarIntro x t
  if let some t := take [.word "var"] ts then
    let (names,t) ← cells 9 t
    return (.cells names,t)
  let (x,t) ← name ts
  let (a,t) ← name (← take [.lb] t)
  let (v,t) ← literal (← take [.rb,.eq] t)
  return (.writeSymbol x a v,← take [.semi] t)

def keys : String → Option Keys
  | "keys" => some .enumerable
  | "getOwnPropertyNames" => some .names
  | "getOwnPropertySymbols" => some .symbols
  | _ => none

def built (t : Tokens) : Option ((String × String) × Tokens) := do
  let (m,t) ← word (← take [.word "Object",.dot] t)
  let (x,t) ← name (← take [.lp] t)
  return ((m,x),t)

def second (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← name (← take [.comma] t)
  return (x,← take [.rp] t)

end Read
end JsProof.Test262.ProxyCall
