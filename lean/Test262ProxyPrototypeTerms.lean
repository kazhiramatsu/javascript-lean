import Test262ProxyPrototypeSyntax

/-!
The regexp atom has one exact spelling including its flag. Its token
cannot occupy a property name or binding position. String and comment
contents are consumed by the shared lexical rules before scanning resumes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyPrototype
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def marker : String := "/(?:)/g"

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'/' :: '(' :: '?' :: ':' :: ')' :: '/' :: 'g' :: rest => do
    guard (!rest.head?.any idPart)
    return ⟨.word marker,line⟩ :: (← scan n false rest)
  | n+1,line,c::cs => do
    let (part,rest) ← Runtime.Lex.read false line c cs
    return part.emit line (← scan n part.after rest)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported prototype token"

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine literal)
open ProxyCall.Read (name)

def property (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← word t
  guard (x != marker)
  return (x,t)

def leaf (ts : Tokens) : Option (Leaf × Tokens) := do
  if let some (v,t) := literal ts then return (.value v,t)
  if let some t := take [.lc,.rc] ts then return (.plain,t)
  if let some t := take [.lb,.rb] ts then return (.array,t)
  if let some t := take [.word "Symbol",.lp] ts then
    let rest := match t with | ⟨.number _,_⟩::rest => rest | _ => t
    return (.symbol,← take [.rp] rest)
  if let some t := take [.word marker] ts then return (.regex,t)
  let (x,t) ← property ts
  if let some tail := take [.dot,.word "prototype"] t then
    guard (["Object","Array","Number","RegExp"].contains x || (name ts).isSome)
    return (.prototype x,tail)
  let (x,t) ← name ts
  return (.varRef x,t)

def primary (ts : Tokens) : Option (Primary × Tokens) := do
  if let some rest := take [.lc] ts then
    if let some t := take [.rc] rest then return (.atom .plain,t)
    let (x,t) ← property rest
    guard (x != "__proto__")
    let (v,t) ← leaf (← take [.colon] t)
    return (.literal x v,← take [.rc] t)
  let (a,t) ← leaf ts
  if let .varRef x := a then
    if let some tail := take [.dot] t then
      let (k,t) ← property tail
      return (.field x (key k),t)
    if let ⟨.lb,_⟩ :: ⟨.number n,_⟩ :: tail := t then
      return (.field x (ProxyCall.indexKey n),← take [.rb] tail)
  return (.atom a,t)

def term (ts : Tokens) : Option (Term × Tokens) := do
  if let some rest := take [.word "Object",.dot,.word "create",.lp] ts then
    let (p,t) ← primary rest
    return (.create p,← take [.rp] t)
  let (p,t) ← primary ts
  return (.simple p,t)

def inner (ts : Tokens) : Option (Inner × Tokens) := do
  if let some t := take [.word "Object",.dot,.word "setPrototypeOf",.lp] ts then
    let (x,t) ← name t
    let (p,t) ← term (← take [.comma] t)
    return (.set x p,← take [.rp,.semi] t)
  if let some t := take [.word "Object",.dot,.word "preventExtensions",.lp] ts then
    let (x,t) ← name t
    return (.prevent x,← take [.rp,.semi] t)
  let (x,t) ← name ts
  if let some rest := take [.addEq,.number 1,.semi] t then return (.add x,rest)
  if let some rest := take [.dot,.word "push",.lp] t then
    let ⟨.str units,_⟩::tail := rest | none
    return (.push x units,← take [.rp,.semi] tail)
  let (v,t) ← term (← take [.eq] t)
  return (.save x v,← take [.semi] t)

def body : Nat → Reader (List Inner × End)
  | 0,_ => none
  | fuel+1,ts => do
    if let some rest := take [.rc] ts then
      return (([],.normal (.simple (.atom (.value .undef)))),rest)
    if let some rest := ProxyOrigin.Read.raiseTest ts then return (([],.raises),rest)
    if let some t := take [.word "return"] ts then
      sameLine t
      let (v,t) ← term t
      return (([],.normal v),← take [.semi,.rc] t)
    let (c,t) ← inner ts
    let ((cs,v),t) ← body fuel t
    return ((c::cs,v),t)

def methodBody (ts : Tokens) : Option (Trap × Tokens) := do
  if let some t := take [.colon,.word "undefined"] ts then return (.absent false,t)
  if let some t := take [.colon,.word "null"] ts then return (.absent true,t)
  let t := (take [.colon,.word "function"] ts).getD ts
  let (xs,t) ← ProxyOrigin.Read.params 5 [] (← take [.lp] t)
  let ((work,v),t) ← body 12 t
  return (.method ⟨xs,work,v⟩,t)

def methods : Nat → Handler → Reader Handler
  | 0,_,_ => none
  | n+1,seen,ts => do
    if let some t := take [.rc] ts then return (seen,t)
    let (x,t) ← property ts
    let m ← Method.ofName x
    guard (!(seen.any fun entry => decide (entry.1 = m)))
    let (trap,t) ← methodBody t
    let more := (m,trap)::seen
    if let some rest := take [.rc] t then return (more,rest)
    methods n more (← take [.comma] t)
end Read
end JsProof.Test262.ProxyPrototype
