import Test262AssignmentOrderSyntax

/-!
Read the entire source, including all log writes, the inactive value
getter, declarations and the exact compareArray call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put lookup)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression Hooks)
open CompoundAccess (require_eq)

namespace Read
open ProtoRealm.Read (take)
open ProxyWith.Read (string)

def cursor (t : Tokens) : Option (Iterator × Tokens) := do
  let (next,t) ← push (← take [.word "var",.word "iterator",.eq,.lc,.word "next",
    .colon,.word "function",.lp,.rp,.lc] t)
  let (done,t) ← push (← take [.lc,.word "get",.word "done",.lp,.rp,.lc] (← returned t))
  let (value,t) ← push (← take [.word "true",.semi,.rc,.comma,.word "get",.word "value",
    .lp,.rp,.lc] (← returned t))
  let (first,t) ← push (← take [.rc,.rc,.semi,.rc,.rc,.semi,.word "var",.word "source",
    .eq,.lc,.rc,.semi,.word "source",.lb,.word "Symbol",.dot,.word "iterator",.rb,.eq,
    .word "function",.lp,.rp,.lc] t)
  let t ← take [.word "iterator",.semi,.rc,.semi] (← returned t)
  return (⟨first,next,done,value⟩,← take [.word "source",.semi,.rc] (← returned t))

def called (t : Tokens) : Option Program := do
  let (source,t) ← start "source" t
  let (mode,t) ← if let some (it,t) := cursor t then
      pure (Sum.inl it,t)
    else do
      let (read,t) ← getter false (← returned t)
      pure (Sum.inr read,← take [.rc] t)
  let (target,t) ← start "target" t
  let t ← returned t
  let t ← match mode with
    | .inl _ => take [.word "target",.eq] t
    | .inr _ => pure t
  let (assigned,t) ← setter false t
  let t ← take [.rc] t
  let (kind,convert,t) ← match mode with
    | .inl it => do
      let (arg,convert,t) ← calledKey "targetKey" "q" t
      pure (Kind.iterator ⟨source,target,arg⟩ it,convert,← take [.lp,.lb] t)
    | .inr read => do
      let (arg1,conv1,t) ← calledKey "sourceKey" "p" t
      let (arg,convert,t) ← calledKey "targetKey" "q" t
      let t ← take [.lp,.lc,.lb,.word "sourceKey",.lp,.rp,.rb,.colon] t
      pure (Kind.property ⟨source,target,arg⟩ arg1 ⟨conv1,read⟩,convert,t)
  let t ← take [.word "target",.lp,.rp,.lb,.word "targetKey",.lp,.rp,.rb] t
  let t ← match mode with
    | .inl _ => take [.rb] t
    | .inr _ => take [.rc] t
  let t ← take [.eq,.word "source",.lp,.rp,.rp,.semi] t
  return ⟨kind,convert,assigned,← compare t⟩

def bound (t : Tokens) : Option Program := do
  let (convert,t) ← converter true "q" (← take [.word "var",.word "targetKey",.eq] t)
  let (source,t) ← converter true "p" (← take [.word "var",.word "sourceKey",.eq] t)
  let (read,t) ← getter true (← take [.word "var",.word "source",.eq] t)
  let (assigned,t) ← setter true (← take [.word "var",.word "target",.eq] t)
  let t ← take [.word "var",.word "env",.eq,.word "new",.word "Proxy",.lp,.lc,.rc,.comma,
    .lc,.word "has",.lp,.word "t",.comma,.word "pk",.rp,.lc] t
  let (title,t) ← string (← take [.word "log",.dot,.word "push",.lp] t)
  let (fallback,t) ← CompoundEnv.Read.numeric (← take [.plus,.word "pk",.rp,.semi,.rc,.rc,
    .rp,.semi,.word "var",.word "defaultValue",.eq] t)
  let t ← take [.semi,.word "with",.lp,.word "env",.rp,.lc,.lp,.lc,.lb,.word "sourceKey",
    .rb,.colon,.word "target",.lb,.word "targetKey",.rb,.eq,.word "defaultValue",.rc,
    .eq,.word "source",.rp,.semi,.rc] t
  return ⟨.bound ⟨source,read⟩ title fallback,convert,assigned,← compare t⟩
end Read

def parse (ts : Tokens) : Option Program := do
  let t ← ProtoRealm.Read.take [.word "var",.word "log",.eq,.lb,.rb,.semi] ts
  Read.called t <|> Read.bound t
end JsProof.Test262.AssignmentOrder
