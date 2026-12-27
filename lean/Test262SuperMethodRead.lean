import Test262SuperMethodSyntax

/-!
Parse both class and object variants of the shadowing and receiver
examples. Keep the expected observations distinct from the property
definitions, and reject lines splitting return from its expression.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperMethod
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Objects.Compound.Property (Expression Hooks)
open JsProof.Test262.Runtime (Lexeme)
namespace Read
open ProtoRealm.Read (take)
open ProxyOrigin.Read (sameLine)
open ObjectBox.Read (assertionEnd)

def queries (t : Tokens) : Option (Query × Query × Tokens) := do
  let (a,t) ← data (← take [.word "method",.lp,.rp,.lc,.word "fromA",.eq] t)
  let (b,t) ← data (← take [.semi,.word "fromB",.eq] t)
  return (a,b,← take [.semi,.rc,.rc] t)

def field (id prop : String) (t : Tokens) : Option (Text × Tokens) := do
  let (v,t) ← text (← take [.word id,.dot,.word "prototype",.dot,.word prop,.eq] t)
  return (v,← take [.semi] t)

def classProbe (t : Tokens) : Option (Query × Query × Data × Tokens) := do
  let t ← take [.word "class",.word "A",.lc,.rc,.word "class",.word "B",.word "extends",
    .word "A",.lc,.rc,.word "class",.word "C",.word "extends",.word "B",.lc] t
  let (first,second,t) ← queries t
  let (aa,t) ← field "A" "fromA" t
  let (ab,t) ← field "A" "fromB" t
  let (bb,t) ← field "B" "fromB" t
  let (ca,t) ← field "C" "fromA" t
  let (cb,t) ← field "C" "fromB" t
  return (first,second,⟨aa,ab,bb,ca,cb⟩,t)

def objectProbe (t : Tokens) : Option (Query × Query × Data × Tokens) := do
  let (aa,t) ← text (← take [.word "var",.word "A",.eq,.lc,.word "fromA",.colon] t)
  let (ab,t) ← text (← take [.comma,.word "fromB",.colon] t)
  let (bb,t) ← text (← take [.rc,.semi,.word "var",.word "B",.eq,.lc,.word "fromB",.colon] t)
  let t ← setParent "B" "A" (← take [.rc,.semi] t)
  let (ca,t) ← text (← take [.word "var",.word "obj",.eq,.lc,.word "fromA",.colon] t)
  let (cb,t) ← text (← take [.comma,.word "fromB",.colon] t)
  let (first,second,t) ← queries (← take [.comma] t)
  return (first,second,⟨aa,ab,bb,ca,cb⟩,← setParent "obj" "B" (← take [.semi] t))

def lookup (host : Host) (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "fromA",.comma,.word "fromB",.semi] t
  let (first,second,values,t) ← match host with
    | .cls => classProbe t
    | .literal => objectProbe t
  let (a,t) ← value "fromA" (← call host t)
  let (b,[]) ← value "fromB" t | none
  return .lookup host ⟨first,second,values,a,b⟩

def self (t : Tokens) : Option Tokens := do
  let t ← take [.lp,.rp,.lc,.word "return"] t
  sameLine t
  take [.word "this",.semi,.rc] t

def parent (host : Host) (t : Tokens) : Option Tokens := do
  let t ← match host with
    | .cls => take [.word "class",.word "Parent",.lc,.word "getThis"] t
    | .literal => take [.word "var",.word "parent",.eq,.lc,.word "getThis",.colon,.word "function"] t
  let t ← self t
  let t ← match host with
    | .cls => some t
    | .literal => take [.comma] t
  let t ← self (← take [.word "get",.word "This"] t)
  match host with
  | .cls => take [.rc,.word "class",.word "C",.word "extends",.word "Parent",.lc] t
  | .literal => take [.rc,.semi,.word "var",.word "obj",.eq,.lc] t

def receiver (host : Host) (t : Tokens) : Option Program := do
  let t ← parent host (← take [.word "var",.word "viaCall",.semi,.word "var",.word "viaMember",.semi] t)
  let (a,t) ← name (← take [.word "method",.lp,.rp,.lc,.word "viaCall",.eq] t)
  guard (decide (a.text = GeneratorMeta.ascii "getThis"))
  let (b,t) ← name (← take [.lp,.rp,.semi,.word "viaMember",.eq] t)
  guard (decide (b.text = GeneratorMeta.ascii "This"))
  let t ← take [.semi,.rc,.rc] t
  let t ← match host with
    | .cls => some t
    | .literal => do setParent "obj" "parent" (← take [.semi] t)
  let t ← assertionEnd (← take (target host) (← same "viaCall" (← call host t)))
  let [] ← assertionEnd (← take (target host) (← same "viaMember" t)) | none
  return .receiver host a b

def instanceCall (t : Tokens) : Option Program := do
  let t ← self (← take [.word "class",.word "X",.lc,.word "method"] t)
  let t ← take [.rc,.word "class",.word "Y",.word "extends",.word "X",.lc,.word "method",
    .lp,.rp,.lc,.word "return"] t
  sameLine t
  let t ← take [.word "super",.dot,.word "method",.lp,.rp,.semi,.rc,.rc,.word "const",.word "y",
    .eq,.word "new",.word "Y",.lp,.rp,.semi] t
  let [] ← assertionEnd (← take [.word "assert",.dot,.word "sameValue",.lp,.word "y",.dot,
    .word "method",.lp,.rp,.comma,.word "y"] t) | none
  return .instance
end Read

def parse (t : Tokens) : Option Program :=
  Read.lookup .cls t <|> Read.lookup .literal t <|> Read.receiver .cls t <|>
    Read.receiver .literal t <|> Read.instanceCall t
end JsProof.Test262.SuperMethod
