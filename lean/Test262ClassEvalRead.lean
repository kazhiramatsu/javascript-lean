import Test262ClassEvalInner

/-!
The outer Script may bind a marker and a sloppy-only global arguments
value. A field evaluates its payload immediately or when a closed arrow
is called. Ordinary receiver access and private access through a method
or constructor are kept separate.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.FieldEval
open Values Objects

namespace Read

structure Site where
  position : Position
  direct : Bool
  text : Text
  deriving Repr

structure Header where
  name : String
  parent : Option String
  field : String
  hidden : Bool
  gate : Gate
  site : Site
  deriving Repr

def localName (s : Setup) (ts : Tokens) : Option (String × Tokens) := do
  let (x,rest) ← word ts
  guard (Realm.available x && s.flag != some x)
  return (x,rest)

def mutable (ts : Tokens) : Option Tokens := do
  let (kind,rest) ← word ts
  guard (kind == "var" || kind == "let")
  return rest

def setup (ts : Tokens) : Option (Setup × Tokens) := do
  let (arg,ts) ←
    if let some rest := take [.word "var",.word "arguments",.assign] ts then do
      let (d,rest) ← literal rest
      pure (some d,← eat .semi rest)
    else some (none,ts)
  if let some rest := mutable ts then
    let (key,tail) ← word rest
    if let some tail := take [.assign,.word "false",.semi] tail then
      guard (Realm.available key)
      return (⟨arg,some key⟩,tail)
  return (⟨arg,none⟩,ts)

def start (ts : Tokens) : Option (String × Bool × Tokens) := do
  if let some rest := eat (.word "class") ts then
    let (name,tail) ← word rest
    guard (className name)
    return (name,false,tail)
  let (name,tail) ← word (← mutable ts)
  guard (className name)
  return (name,true,← take [.assign,.word "class"] tail)

def endClass (expression : Bool) (ts : Tokens) : Option Tokens :=
  if expression then terminate ts else some ((eat .semi ts).getD ts)

def base (ts : Tokens) : Option (String × Tokens) := do
  let (name,expr,ts) ← start ts
  return (name,← endClass expr (← take [.lc,.rc] ts))

def call (ts : Tokens) : Option (Bool × Text × Tokens) := do
  let direct := take [.word "eval",.lp] ts
  let ts ← match direct with
    | some rest => some rest
    | none => take [.lp,.natural 0,.comma,.word "eval",.rp,.lp] ts
  let ⟨.text src,_⟩::rest := ts | none
  return (direct.isSome,src,← eat .rp rest)

def block (env : Setup) (ts : Tokens) : Option (Site × Tokens) := do
  let (x,ts) ← localName env (← mutable ts)
  let ts ← eat .assign ts
  if let some xs := arrow ts then
    if let some ys := eat .lc xs then
      let (direct,text,tail) ← call ys
      let tail ← eat .rc (← terminate tail)
      let final ← take [.word x,.lp,.rp] (← terminate tail)
      return (⟨.nested false,direct,text⟩,← eat .rc (← terminate final))
    let (direct,text,tail) ← call xs
    let tail ← noLine (← eat (.word "return") (← terminate tail))
    let final ← take [.word x,.lp,.rp] tail
    return (⟨.nested true,direct,text⟩,← eat .rc (← terminate final))
  let (direct,text,tail) ← call ts
  let final ← take [.word x,.lp,.rp] (← terminate tail)
  return (⟨.bindAndCall,direct,text⟩,← eat .rc (← terminate final))

def site (env : Setup) (ts : Tokens) : Option (Site × Tokens) := do
  if let some xs := arrow ts then
    if let some ys := eat .lc xs then return ← block env ys
    let (direct,text,rest) ← call xs
    return (⟨.thunk,direct,text⟩,rest)
  let (direct,text,rest) ← call ts
  return (⟨.field,direct,text⟩,rest)

def key : Tokens → Option (String × Bool × Tokens)
  | ⟨.word x,_⟩::rest => if Realm.available x && x != "get" && x != "set" then
      some (x,false,rest) else none
  | ⟨.hidden x,_⟩::rest => if Realm.available x then some (x,true,rest) else none
  | _ => none

def gate (hidden derived : Bool) (name : String) (ts : Tokens) : Option (Gate × Tokens) := do
  if (eat .rc ts).isSome then return (.none,ts)
  guard hidden
  let (label,rest) ← word ts
  let rest ← take [.lp,.rp,.lc] rest
  let getter := eat (.word "return") rest
  let rest ← if let some xs := getter then noLine xs else some rest
  let rest ← take [.word "this",.dot,.hidden name] rest
  let invoke := take [.lp,.rp] rest
  let tail ← eat .rc (← terminate (invoke.getD rest))
  if label == "constructor" then
    guard (!derived && getter.isNone && invoke.isSome)
    return (.constructor,tail)
  guard (label == name && (invoke.isSome || getter.isSome))
  return (.method invoke.isSome getter.isSome,tail)

def header (env : Setup) (ts : Tokens) : Option (Header × Tokens) := do
  let (parent,ts) := match base ts with
    | some (x,tail) => (some x,tail)
    | none => (none,ts)
  let (name,expr,ts) ← start ts
  let ts ← match parent with
    | some x => do
      guard (x != name)
      take [.word "extends",.word x] ts
    | none => some ts
  let (field,hidden,ts) ← key (← eat .lc ts)
  let (payload,rest) ← site env (← eat .assign ts)
  let (extra,rest) ← gate hidden parent.isSome field (← terminate rest)
  return (⟨name,parent,field,hidden,extra,payload⟩,← endClass expr (← eat .rc rest))

end Read
end JsProof.Test262.Classes.FieldEval
