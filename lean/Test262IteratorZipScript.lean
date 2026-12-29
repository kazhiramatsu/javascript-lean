import Test262IteratorZipRead

/-!
Parse named literal iterators, mode loops over primitive string arrays,
explicit requests and re-entry from a return handler. Closure references
are limited to bound, non-shadowing names. A missing identifier rejects
the script before the corresponding invocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZip
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open KeyedTable.Read (Reader take datum label word Atom)
open IteratorStream.Read (list commaList)
open Iteration.Helper (Request)

def staticMethod : Reader Bool := fun t => do
  let (name,t) ← word (← take [.word "Iterator",.dot] t)
  let t ← take [.lp] t
  match name with
  | "zip" => return (false,t)
  | "zipKeyed" => return (true,t)
  | _ => none

def ref (keyed : Bool) : Reader (String × String) := fun t => do
  if keyed then
    if let some t := take [.word "a",.colon,.word "underlying"] t then
      return (("a","underlying"),t)
  let (name,t) ← sourceName t
  return ((name,name),t)

def invoke (loop : Bool) : Reader Input := fun t => do
  let (keyed,t) ← staticMethod (← decl "it" t)
  let (xs,t) ← if keyed then do
    commaList (ref true) .rc 10 (← take [.lc] t)
    else list (ref false) t
  if let some u := take [.rp,.semi] t then
    guard (!loop)
    return (⟨keyed,xs,.absent⟩,u)
  let t ← take [.comma,.lc,.word "mode"] t
  if loop then
    return (⟨keyed,xs,.absent⟩,← take [.rp,.semi] (← endObj t))
  let (m,t) ← string (← take [.colon] t)
  return (⟨keyed,xs,.text m⟩,← take [.rp,.semi] (← endObj t))

def sources (custom : Bool) : Nat → Reader (List (String × Source))
  | 0 => fun _ => none
  | fuel+1 => fun t => do
    if let some (entry,t) := regular custom t then
      let (rest,t) ← sources custom fuel t
      return (entry::rest,t)
    return ([],t)

def block (custom : Bool) : Reader (List Action) := fun t => do
  let (xs,t) ← if let some (q,u) := request t then
    some ([Action.request q .effect],u)
    else some ([],t)
  let ((q,e),t) ← caught custom t
  let (trace,t) ← assertLog t
  return (xs ++ [.request q (.throws e),trace],t)

def reset := take [.word "log",.dot,.word "length",.eq,.decimal 0,.semi]

def modeLoop (custom : Bool) (modes : List Text) : Reader (List Action) := fun input => do
  let start ← take [.word "for",.lp,.word "var",.word "mode",.word "of",.word "modes",.rp,.lc] input
  let (spec,t) ← invoke true start
  let (inside,t) ← block custom t
  let t ← take [.rc] (← reset t)
  let actions := modes.flatMap fun s => .start {spec with mode := .text s} :: (inside ++ [.reset])
  return (actions,t)

def loggedScript (t : Tokens) : Option Program := do
  let (modes,t) ← if let some t := decl "modes" t then do
    let (items,t) ← list string t
    guard (!items.isEmpty)
    some (some items,← take [.semi] t)
    else some (none,t)
  let declaration := take [.word "function",.word "ExpectedError",.lp,.rp,.lc,.rc] t
  let (entries,t) ← sources declaration.isSome 7 (← initLog (declaration.getD t))
  guard (!entries.isEmpty)
  let (xs,t) ← match modes with
    | none => some ([],t)
    | some ms => modeLoop declaration.isSome ms t
  let (args,t) ← invoke false t
  let (rest,[]) ← block declaration.isSome t | none
  return ⟨entries,xs ++ (.start args::rest)⟩

def count : Reader Action := fun t => do
  let (n,t) ← natural (← take [.word "returnCallCount",.comma] (← same t))
  return (.count n,← endCheck t)

def returnCheck : Reader (Request × Bool) := fun t => do
  if let some u := decl "result" t then
    let (q,t) ← request u
    return ((q,false),← isDone true true t)
  let ((q,.typeError),t) ← caught false t | none
  return ((q,true),t)

def reentrant : Reader Source := fun t => do
  let t ← body "next" (← take [.lc] (← decl "underlying" t))
  let (n,t) ← raises false t <|> returned t
  let t ← body "return" (← take [.rc,.comma] t)
  let t ← take [.word "returnCallCount",.word "+=",.decimal 1,.semi] t
  let ((q,busy),t) ← returnCheck t
  let (.plain,t) ← returned t | none
  return (.reenter n q busy,← take [.semi] (← endObj (← take [.rc] t)))

def observeRow : Reader Expected := fun t => do
  if let some u := compare t then
    let (v,t) ← natural (← take [.word "result",.dot,.word "value",.comma,.lb] u)
    return (.array v,← endCheck (← take [.rb] t))
  let t ← take [.word "result",.dot,.word "value",.dot,.word "a",.comma] (← same t)
  let (v,t) ← natural t
  return (.keyed "a" v,← endCheck t)

def reentry (t : Tokens) : Option Program := do
  let (src,t) ← reentrant (← take [.decimal 0,.semi] (← decl "returnCallCount" t))
  let (args,t) ← invoke false t
  let (early,t) ← if let some t := decl "result" t then do
    let (q,t) ← request t
    let (expected,t) ← observeRow t
    some ([Action.request q expected],← isDone false false t)
    else some ([],t)
  let (a,t) ← count t
  let (q,t) ← request (← decl "result" t)
  let (b,[]) ← count (← isDone true true t) | none
  return ⟨[("underlying",src)],.start args :: (early ++ [a,.request q (.done true),b])⟩

end Read
end JsProof.Test262.IteratorZip
