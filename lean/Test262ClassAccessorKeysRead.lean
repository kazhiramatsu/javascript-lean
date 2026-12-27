import Test262ClassAccessorKeysSyntax

/-!
Publication occurs only after both computed names complete. The loop
form instead publishes each of two distinct classes, performs one
operation and leaves the loop by an unconditional break.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassAccessorKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open ClassStatic (StateAfter)
open JsProof.Test262.Runtime (Lexeme)

namespace Read
open ProtoRealm.Read (take Reader)
open ClassSchedule.Read (text)

def joinText (t : Tokens) : Option (Join × Tokens) := do
  let (a,t) ← text (← take [.word "_",.eq] t)
  let (b,t) ← text (← take [.plus] t)
  return (⟨a,b⟩,t)

def concat (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "_",.semi,.word "var",.word "stringSet",.semi] t
  let decl := take [.word "class",.word "C",.lc] t
  let t ← if let some t := decl then some t else
    take [.word "var",.word "C",.eq,.word "class",.lc] t
  let (g,x,t) ← getter joinText t
  let (s,y,t) ← setter joinText "stringSet" t
  let t ← take (if decl.isSome then [.rc] else [.rc,.semi]) t
  uses (.concat decl.isSome x y) g s t

def pause (t : Tokens) : Option (Unit × Tokens) := do
  return ((),← take [.word "yield"] t)

def send (t : Tokens) : Option (Text × Tokens) := do
  let (v,t) ← text (← take [.word "iter",.dot,.word "next",.lp] t)
  return (v,← take [.rp,.semi] t)

def generator (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "yieldSet",.comma,.word "C",.comma,.word "iter",.semi,
    .word "function",.star,.word "g",.lp,.rp,.lc] t
  let decl := take [.word "class",.word "C_",.lc] t
  let t ← if let some t := decl then some t else
    take [.word "C",.eq,.word "class",.lc] t
  let (g,_,t) ← getter pause t
  let (s,_,t) ← setter pause "yieldSet" t
  let t ← take (if decl.isSome then [.rc,.word "C",.eq,.word "C_",.semi] else [.rc,.semi]) t
  let t ← take [.rc,.word "iter",.eq,.word "g",.lp,.rp,.semi,.word "iter",.dot,.word "next",
    .lp,.rp,.semi] t
  let (a,t) ← send t
  let (b,t) ← send t
  uses (.yielded decl.isSome a b) g s t

def membership (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← text t
  return (s,← take [.word "in",.word "empty"] t)

def loopStart := take [.word "for",.lp,.word "C",.eq,.word "class",.lc]
def loopBody := take [.rc,.semi,.semi,.rp,.lc]
def loopEnd := take [.word "break",.semi,.rc]

def loop (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "empty",.eq,.word "Object",.dot,.word "create",.lp,.word "null",
    .rp,.semi,.word "var",.word "C",.comma,.word "value",.semi] t
  let (g,x,t) ← getter membership (← loopStart t)
  let (a,t) ← site (← take [.word "value",.eq] (← loopBody t))
  let (v,t) ← saved "value" (← loopEnd (← take [.semi] t))
  let (s,y,t) ← setter membership "value" (← loopStart t)
  let (b,t) ← write (← loopBody t)
  let (result,[]) ← saved "value" (← loopEnd t) | none
  return ⟨.loop x y,g,s,⟨a,v⟩,b,result⟩
end Read

def parse (t : Tokens) : Option Program :=
  Read.concat t <|> Read.generator t <|> Read.loop t
end JsProof.Test262.ClassAccessorKeys
