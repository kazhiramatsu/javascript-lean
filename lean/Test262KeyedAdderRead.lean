import Test262KeyedAdderSyntax

/-!
Each admitted assertion reads the original stored receiver, arguments,
count or collection. Comparison indexes and both sides are retained.
Only a syntactic comparison of arrays requests the array helper.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedAdder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Leaf Item Initial Source)
open KeyedConstructor (ErrorName)

namespace Read
open KeyedTable.Read (Reader take word label items item leaf initial kind name endStmt)

def number : Reader Nat
  | ⟨.decimal n,_,_⟩::t => do guard (decide (n < 64));return (n,t)
  | _ => none

def position : Reader Nat := fun t => do
  let (i,t) ← number (← take [.lb] t)
  return (i,← take [.rb] t)

def check : Reader Check := fun t => do
  if let some t := take [.word "counter"] t then return (.counter,t)
  if let some t := take [.word "Object",.dot,.word "getPrototypeOf",.lp] t then
    let (x,t) ← name t
    return (.proto x,← take [.rp] t)
  if let some (x,t) := buffer t then
    if let some t := take [.dot,.word "length"] t then return (.length x,t)
    let (i,t) ← position t
    if let some t := take [.dot] t then
      let (y,t) ← word t
      guard (["_this","key","value"].contains y)
      return (.node x i (some y),t)
    return (.node x i none,t)
  let (x,t) ← name t
  return (.size x,← take [.dot,.word "size"] t)

def compare : Reader Cmd := fun t => do
  if let some t := take [.word "added",.comma,.lb] t then
    let (xs,t) ← items leaf .rb 16 t
    return (.list xs,← label t)
  let (i,t) ← position (← take [.word "results"] t)
  let (j,t) ← position (← take [.comma,.word "iterable"] t)
  return (.pair i j,← label t)

def ctor : Reader (Brand × Feed) := fun t => do
  let (b,t) ← kind (← take [.word "new"] t)
  if let some t := take [.lp,.word "iterable",.rp] t then return ((b,.captured),t)
  let (x,t) ← initial t
  return ((b,.direct x),t)

def assertion : Reader Cmd := fun t => do
  let t ← take [.word "assert"] t
  if let some t := take [.lp] t then
    let (x,t) ← name t
    let (b,t) ← kind (← take [.word "instanceof"] t)
    return (.belongs x b,← label t)
  let (m,t) ← word (← take [.dot] t)
  let t ← take [.lp] t
  match m with
  | "sameValue" =>
    let (c,t) ← check t
    let (v,t) ← leaf (← take [.comma] t)
    return (.same c v,← label t)
  | "compareArray" => compare t
  | "throws" =>
    let (e,t) ← KeyedConstructor.Read.errorName true t
    let ((b,x),t) ← ctor (← take [.comma,.word "function",.lp,.rp,.lc] t)
    return (.construct b x none (some e),← label (← take [.semi,.rc] t))
  | _ => none

def bind : Reader Cmd := fun t => do
  let t ← take [.word "var"] t
  if let some t := take [.word "counter",.eq,.decimal 0] t then return (.counter,t)
  if let some (x,t) := buffer t then return (.buffer x,← take [.eq,.lb,.rb] t)
  if let some t := take [.word "iterable",.eq,.lb] t then
    let (xs,t) ← items item .rb 16 t
    return (.capture xs,t)
  if let some (x,u) := saved t then
    let u ← take [.eq] u
    if let some (b,u) := member u then return (.remember x b,u)
  let (x,t) ← name t
  let t ← take [.eq] t
  if let some ((b,src),t) := ctor t then return (.construct b src (some x) none,t)
  let (v,t) ← leaf t
  return (.variable x v,t)

def anonymous : Reader Cmd := fun t => do
  let ((b,src),t) ← ctor t
  return (.construct b src none none,t)

def body : Nat → Tokens → Option (List Cmd)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.word "function",.word "MyError",.lp,.rp,.lc,.rc] t then
      return .user::(← body n ((take [.semi] t).getD t))
    let (cmd,t) ← assertion t <|> bind t <|> anonymous t <|> change t <|> getter t
    return cmd::(← body n (← endStmt t))

end Read

def parse (t : Tokens) : Option Program := do
  let cmds ← Read.body 48 t
  guard (cmds.any Cmd.observes)
  return ⟨cmds⟩
end JsProof.Test262.KeyedAdder
