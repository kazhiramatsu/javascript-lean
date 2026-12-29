import Test262IteratorZipOpenRead

/-!
Exercise GetIteratorFlattenable failures in ordinary positional and
keyed input loops. The source's iterator/error entries, log and close
order expectations are independent of the actual iterator operations.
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

def bad : Reader Bad := fun t => do
  if let some (s,t) := string t then return (.text s,t)
  let t ← take [.lc] t
  if let some u := iterator t then
    return (.iteratorCall,← endObj (← expect u))
  let t ← take [.word "get"] t
  if let some u := iterator t then
    return (.iteratorGetter,← endObj (← expect u))
  return (.nextGetter,← endObj (← expect (← body "next" t)))

def entry : Reader (Bad × IteratorZip.Failure) := fun t => do
  let (b,t) ← bad (← take [.lc,.word "iterator",.colon] t)
  let (e,t) ← failure true (← take [.comma,.word "error",.colon] t)
  return ((b,e),← endObj t)

def badInputs (t : Tokens) : Option Program := do
  let (rows,t) ← list entry (← decl "badIterators" (← emptyClass t))
  guard (!rows.isEmpty)
  let t ← take [.semi,.word "function",.word "makeIterables",.lp,.word "badIterator",.rp,.lc] t
  let (subjects,t) ← firstTwo t
  let (outer,t) ← if let some (args,t) := fromArray true t then some (some args,t)
    else do
      let t ← take [.word "first",.comma,.word "second",.comma,.word "badIterator"] (← begin "iterables" t)
      some (none,← endLiteral t)
  let t ← nonLine (← take [.word "return"] t)
  let t ← take [.lc,.word "log",.comma,.word "iterables",.rc,.semi,.rc] t
  let t ← take [.lc,.word "iterator",.comma,.word "error",.rc,.word "of",.word "badIterators",.rp,.lc] (← loop t)
  let t ← take [.word "var",.lc,.word "log",.comma,.word "iterables",.rc,.eq,
    .word "makeIterables",.lp,.word "iterator",.rp,.semi] t
  let ((keyed,log),t) ← check "error" t
  guard (keyed == outer.isNone)
  let [] ← take [.rc] t | none
  let trials := rows.map fun (b,e) =>
    let input := match outer with
      | none => Input.keyed b
      | some (n,r) => Input.outer n r (some b)
    Probe.mk input (some e) log
  return ⟨subjects,trials⟩

def options (param : Bool) : Reader (Text × Text × Option Datum) := fun t => do
  let t ← if param then take [.word "options",.eq] t else decl "options" t
  let t ← getter "mode" (← take [.lc] t)
  let (m,t) ← message t
  let t ← nonLine (← take [.word "return"] t)
  let (arg,t) ← if param then do
    some (none,← take [.word "mode"] t)
    else do
      let (d,t) ← datum t
      some (some d,t)
  let t ← getter "padding" (← take [.semi,.rc,.comma] t)
  let (p,t) ← message t
  let t ← nonLine (← take [.word "return"] t)
  let t ← endLiteral (← take [.lb,.rb,.semi,.rc] t)
  let (false,t) ← staticMethod t | none
  let t ← take [.word "iterables",.comma,.word "options",.rp,.semi] t
  return ((m,p,arg),t)

def ordering (t : Tokens) : Option Program := do
  let (i,t) ← message (← iterator (← begin "iterables" (← initLog t)))
  let t ← body "next" (← take [.comma] (← returnThis t))
  let (.result true (.primitive .undef),t) ← returned t | none
  let t ← endLiteral (← take [.rc] t)
  let ((m,p,some v),t) ← options false t | none
  let (log,t) ← trace t
  let (modes,t) ← list datum (← take [.word "mode",.word "of"] (← loop t))
  let t ← reset (← take [.rp,.lc] t)
  let ((m',p',none),t) ← options true t | none
  let (log',t) ← trace t
  let [] ← take [.rc] t | none
  return ⟨[],⟨.order i m p v,none,log⟩::modes.map (fun d => ⟨.order i m' p' d,none,log'⟩)⟩

end Read
end JsProof.Test262.IteratorZipOpen
