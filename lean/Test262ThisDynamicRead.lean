import Test262ThisDynamicEval

/-!
Only declarations with a dedicated binding and assignments to the original global object publish the target. The optional grouping around a dynamically created function and the grouping around its invocation consume distinct delimiters. Return and throw keep the line-terminator restrictions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisDynamic
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (Store V typeofValue)
open FunctionThis (initial)
open ThisForward (dispatch root Frame Site Reader)
open ThisNest (bare classified)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)

open AsyncFromSync (take start)
open ThisForward (directive finishIf)

def declaration : Reader Target := fun ts => do
  let (property,t) ←
    if let some u := take [.word "function",.word "f"] ts then some (false,u)
    else do pure (true,← take [.word "this",.dot,.word "f",.eq,.word "function"] ts)
  let (force,t) ← directive (← take [.lp,.rp,.lc] t)
  let t ← take [.word "this"] (← start "return" t)
  let (different,t) ← match t with
    | ⟨.word "!==",_⟩::u => some (true,u)
    | ⟨.same,_⟩::u => some (false,u)
    | _ => none
  pure (⟨property,force,different⟩,← take [.word "undefined",.semi,.rc,.semi] t)

def operation : Reader Source := fun ts => do
  if let some arg := evaluated false ts then return arg
  let (s,t) ← match ts with
    | ⟨.lp,_⟩::t => do
      let (src,u) ← maker t
      pure (src,← take [.rp] u)
    | _ => maker ts
  pure (s,← take [.lp,.rp] t)

def inner : Reader (Site × Source)
  | ⟨.lp,_⟩::⟨.word "function",_⟩::ts => do
    let (force,t) ← directive (← take [.lp,.rp,.lc] ts)
    let (s,t) ← operation (← start "return" t)
    pure ((.anonymous force,s),← take [.semi,.rc,.rp,.lp,.rp] t)
  | ts => do
    let (s,t) ← operation ts
    pure ((.script,s),t)

def grouped : Reader (Site × Source) := fun ts => do
  if let some op := inner ts then return op
  let (op,t) ← inner (← take [.lp] ts)
  pure (op,← take [.rp] t)

def through : Reader Program := fun ts => do
  let (target,t) ← declaration ts
  let (guarded,t) ← if let some t := take [.word "assert",.lp] t then some (false,t)
    else do pure (true,← take [.word "if",.lp,.bang] t)
  let ((site,src),t) ← grouped t
  let t ← if guarded then finishIf t else take [.rp,.semi] t
  pure (⟨site,some target,guarded,⟨src,.truth⟩,none⟩,t)

def readProgram (ts : Tokens) : Option (Program × Tokens) :=
  match ts with
  | ⟨.word "var",_⟩::⟨.word "f",_⟩::_ => captured ts
  | ⟨.word "var",_⟩::⟨.word "global",_⟩::_ => procedure ts
  | ⟨.word "function",_⟩::_ | ⟨.word "this",_⟩::_ => through ts
  | _ => top ts

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.ThisDynamic
