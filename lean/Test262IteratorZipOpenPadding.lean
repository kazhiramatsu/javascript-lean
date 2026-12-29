import Test262IteratorZipOpenBad

/-!
Read iterable or keyed padding failures. IteratorStepValue can fail
while calling next, while reading done, or while reading value. A return
getter on an inner iterator is distinct from a return method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipOpen
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open KeyedTable.Read (take datum label word Reader)
open IteratorStream.Read (list)
open IteratorZip.Read (same endCheck func decl thrown body nonLine endObj natural initLog
  failure raises returned logged staticMethod push closePush reset string)

def callback : Reader IteratorZip.Method := fun t => do
  let (tag,t) ← if let some (s,t) := message t then some (some s,t) else some (none,t)
  let (reply,t) ← raises true t <|> returned t <|> some (IteratorZip.Reply.empty,t)
  return (⟨tag,reply⟩,← take [.rc] t)

def custom : Reader PaddingNext := fun t => do
  let t ← take [.lc] (← nonLine (← take [.word "return"] t))
  if let some u := getter "done" t then
    let t ← getter "value" (← take [.comma] (← expect u))
    let (s,t) ← message t
    let t ← endObj (← take [.rc] t)
    return (.doneGetter s,← take [.semi,.rc] t)
  let t ← getter "value" (← take [.word "done",.colon,.word "false",.comma] t)
  let t ← endObj (← expect t)
  return (.valueGetter,← take [.semi,.rc] t)

def padIter : Reader Padding := fun t => do
  let t ← iterator t
  let failed := expect t
  let t ← failed <|> returnThis t
  let t ← body "next" (← take [.comma] t)
  let (advance,t) ← if let some r := custom t then some r
    else do
      let (n,t) ← callback t
      some (PaddingNext.method n,t)
  let (finish,t) ← callback (← body "return" (← take [.comma] t))
  return (.iterable failed.isSome advance finish,t)

def padKeyed : Reader Padding := fun t => do
  let (a,t) ← callback (← getter "first" t)
  let (b,t) ← callback (← getter "second" (← take [.comma] t))
  let (c,t) ← callback (← getter "third" (← take [.comma] t))
  return (.keyed a b c,t)

def padProbe : Reader Probe := fun t => do
  let t ← begin "padding" t
  let (pad,t) ← padIter t <|> padKeyed t
  let (keyed,t) ← expected "ExpectedError" (← endLiteral t)
  let t ← take [if keyed then .lc else .lb,.word "first",.comma,.word "second",.comma,.word "third"] t
  let t ← take [if keyed then .rc else .rb,.comma,.lc,.word "mode",.colon] t
  let (mode,t) ← string t
  let input := Input.padding mode pad
  guard (input.isKeyed == keyed)
  let (log,t) ← finalTrace (← take [.comma,.word "padding",.rc] t)
  return (⟨input,some .expected,log⟩,t)

def more : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← padProbe (← reset t)
    return x :: (← more n t)

def padding (t : Tokens) : Option Program := do
  let (xs,t) ← firstTwo t
  let (third,t) ← subject "third" t
  let t ← take [.word "function",.word "ExpectedError",.lp,.rp,.lc,.rc] t
  let (p,t) ← padProbe t
  return ⟨xs ++ [third],p::(← more 3 t)⟩

end Read

def parse (t : Tokens) : Option Program :=
  Read.ordering t <|> Read.padding t <|> Read.openFailure t <|> Read.badInputs t
end JsProof.Test262.IteratorZipOpen
