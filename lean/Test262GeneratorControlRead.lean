import Test262GeneratorControlSyntax

/-!
Complete block and Script reader. The source grammar has one generator and optionally a user exception constructor. Every generator statement has a semicolon or a closed compound block. Restricted line boundaries for yield, return and throw are preserved.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorControl
open Values Objects

namespace Read
open YieldDelegate.Read (eat name primitive sameLine atom method separated names)

def ctorName : Reader String
  | t@⟨.word x,_⟩ :: ts =>
    if x == "Error" || x == "Test262Error" || x == "TypeError"
    then some (x,ts) else name (t :: ts)
  | _ => none

def expression (ts : Tokens) : Option (Expr × Tokens) := do
  if let some tail := eat [.word "new"] ts then
    let (x,tail) ← ctorName tail
    return (.construct x,← eat [.lp,.rp] tail)
  let (a,ts) ← atom ts
  return (.atom a,ts)

def operand (optional : Bool) (ts : Tokens) : Option (Expr × Tokens) := do
  if optional then
    if let some tail := eat [.semi] ts then return (undef,tail)
  guard (sameLine ts)
  let (v,tail) ← expression ts
  return (v,← eat [.semi] tail)

def send (ts : Tokens) : Option (Send × Tokens) := do
  let (target,ts) ← name ts
  let (m,ts) ← method (← eat [.dot] ts)
  let ts ← eat [.lp] ts
  if let some rest := eat [.rp] ts then return (⟨target,m,undef⟩,rest)
  let (e,tail) ← expression ts
  return (⟨target,m,e⟩,← eat [.rp] tail)

def statement (ts : Tokens) : Option (Statement × Tokens) := do
  if let some tail := eat [.word "yield"] ts then
    let (v,tail) ← operand true tail
    return (.pause v,tail)
  if let some tail := eat [.word "return"] ts then
    let (v,tail) ← operand true tail
    return (.leave v,tail)
  if let some tail := eat [.word "throw"] ts then
    let (e,tail) ← operand false tail
    return (.raise e,tail)
  if let some (q,tail) := send ts then return (.call q,← eat [.semi] tail)
  let (x,ts) ← name ts
  if let ⟨.addEq,_⟩ :: ⟨.number n,_⟩ :: ⟨.semi,_⟩ :: rest := ts then
    return (.count x n,rest)
  let (key,ts) ← name (← eat [.dot] ts)
  let (v,ts) ← operand true (← eat [.eq,.word "yield"] ts)
  return (.assignYield x key v,ts)

def block : Nat → Reader Block
  | 0,_ => none
  | _+1,⟨.rc,_⟩ :: ts => some (.done,ts)
  | n+1,ts => do
    if let some tail := eat [.word "try",.lc] ts then
      let (body,tail) ← block n tail
      let (param,handler,tail) ← if let some tail := eat [.word "catch",.lp] tail then do
        let (x,tail) ← name tail
        let (handler,tail) ← block n (← eat [.rp,.lc] tail)
        pure (some x,handler,tail)
      else pure (none,Block.done,tail)
      let (cleanup,tail) ← if let some tail := eat [.word "finally",.lc] tail then
        block n tail
      else do
        guard param.isSome
        pure (.done,tail)
      let (rest,tail) ← block n tail
      return (.attempt body param handler cleanup rest,tail)
    let (op,tail) ← statement ts
    let (rest,tail) ← block n tail
    return (.act op rest,tail)

def field (ts : Tokens) : Option ((String × Datum) × Tokens) := do
  let (key,ts) ← name ts
  let (v,ts) ← primitive (← eat [.colon] ts)
  return ((key,v),ts)

def initial (ts : Tokens) : Option (Initial × Tokens) := do
  if let some tail := eat [.lc] ts then
    let (xs,tail) ← separated field .rc 17 tail
    return (.object xs,tail)
  if let some (x,tail) := name ts then
    if let some tail := eat [.lp,.rp] tail then return (.start x,tail)
  let (e,ts) ← expression ts
  return (.value e,ts)

def term (ts : Tokens) : Option (Term × Tokens) := do
  if let some tail := eat [.word "typeof"] ts then
    let (x,tail) ← name tail
    return (.kind x,tail)
  if let some (x,tail) := name ts then
    if let some tail := eat [.dot] tail then
      let (key,tail) ← name tail
      return (.field x key,tail)
  let (a,ts) ← atom ts
  return (.atom a,ts)

def assertion (ts : Tokens) : Option (Command × Tokens) := do
  if let some tail := eat [.word "throws",.lp] ts then
    let (ctor,tail) ← ctorName tail
    let (q,tail) ← send (← eat [.comma,.word "function",.lp,.rp,.lc] tail)
    return (.ask (.check ctor) q,← eat [.semi,.rc,.rp,.semi] tail)
  let (x,ts) ← term (← eat [.word "sameValue",.lp] ts)
  let (y,ts) ← term (← eat [.comma] ts)
  let ts := match ts with
    | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: rest => rest
    | rest => rest
  return (.same x y,← eat [.rp,.semi] ts)

def command (ts : Tokens) : Option (Command × Tokens) := do
  if let some tail := eat [.word "function",.star] ts then
    let (x,tail) ← name tail
    let (b,tail) ← block 33 (← eat [.lp,.rp,.lc] tail)
    return (.generator x b,tail)
  if let some tail := eat [.word "function"] ts then
    let (x,tail) ← name tail
    return (.ctor x,← eat [.lp,.rp,.lc,.rc] tail)
  if let some tail := eat [.word "assert",.dot] ts then return ← assertion tail
  if let some (q,tail) := send ts then return (.ask .ignore q,← eat [.semi] tail)
  let (decl,ts) := match eat [.word "var"] ts with
    | some rest => (true,rest)
    | none => (false,ts)
  let (x,ts) ← name ts
  if decl then
    if let some (xs,tail) := names 16 ts then return (.reserve (x :: xs),tail)
  let ts ← eat [.eq] ts
  if let some (q,tail) := send ts then
    if let some tail := eat [.dot,.word "value",.semi] tail then
      return (.ask (.save decl x true) q,tail)
    return (.ask (.save decl x false) q,← eat [.semi] tail)
  let (init,ts) ← initial ts
  return (.set decl x init,← eat [.semi] ts)

def commands : Nat → Tokens → Option (List Command)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let (c,tail) ← command ts
    return c :: (← commands n tail)

end Read

def parse (ts : Tokens) : Option Program := do return ⟨← Read.commands 65 ts⟩
end JsProof.Test262.GeneratorControl
