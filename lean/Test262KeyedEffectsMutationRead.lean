import Test262KeyedEffectsOrderRead

/-!
Mutation sites in a getter, a has branch, a generator continuation,
or an iterator step are distinct. The final receiver assertion and the
method result are both mandatory.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open KeyedTable.Read (Reader take datum number word)
open KeyedCombine.Read (array)
open KeyedLike.Read (thrown)

def edit : Reader Edit := fun t => do
  let (x,t) ← word (← take [.word "baseSet",.dot] t)
  guard (x == "add" || x == "delete")
  let (v,t) ← datum (← take [.lp] t)
  return (if x == "add" then .insert v else .erase v,← take [.rp,.semi] t)

def edits : Nat → Reader (List Edit)
  | 0 => fun _ => none
  | n+1 => fun t => do
    if let some (e,t) := edit t then
      let (es,t) ← edits n t
      return (e::es,t)
    return ([],t)

def changing : Reader Changing := fun t => do
  let t ← take [.word "function",.word "mutatingIterator",.lp,.rp,.lc,
    .word "let",.word "index",.eq,.decimal 0,.semi,.word "let",.word "values",.eq] t
  let (vs,t) ← array t
  let t ← take [.semi,.word "return",.lc,.word "next",.lp,.rp,.lc] t
  let first := strictZero t
  let (es,t) ← edits 32 (first.getD t)
  let t ← if first.isSome then take [.rc] t else some t
  let t ← take [.word "return",.lc,.word "done",.colon,.word "index",.word ">="] t
  let (limit,t) ←
    if let some (n,t) := nat t then some (some n,t)
    else do pure (none,← take [.word "values",.dot,.word "length"] t)
  let t ← take [.comma,.word "value",.colon,.word "values",.lb,.word "index"] t
  let t ← KeyedScan.postfixInc t
  let t ← take [.rb,.comma,.rc,.semi,.rc,.comma,.rc,.semi,.rc] t
  return (⟨vs,first.isSome,es,limit⟩,t)

def arm : Reader Arm := fun t => do
  let (v,t) ← comparison t
  let (es,t) ← edits 32 t
  if let some t := take [.rc] t then return (⟨v,es,none⟩,t)
  let (reply,t) ← hasValue t
  return (⟨v,es,some reply⟩,t)

def body : Nat → Reader Has
  | 0 => fun _ => none
  | n+1 => fun t => do
    if let some (a,t) := arm t then
      let (h,t) ← body n t
      return ({h with arms := a::h.arms},t)
    let (ret,t) ← hasValue t
    return ({fallback := ret},t)

def mutatingHas : Reader (Option (List Edit) × Has) := fun t => do
  if let some t := take [.word "get",.word "has",.lp,.rp,.lc] t then
    let (es,t) ← edits 32 t
    let t ← thrown (← take [.word "return",.word "function",.lp,.rp,.lc] t)
    return ((some es,{}),← take [.semi,.rc,.comma] t)
  let (f,t) ← body 16 (← take [.word "has",.lp,.word "v",.rp,.lc] t)
  return ((none,f),← take [.comma] t)

def pauses : Nat → Reader (List (List Edit × Datum))
  | 0 => fun _ => none
  | n+1 => fun t => do
    if let some t := take [.rc] t then return ([],t)
    let (es,t) ← edits 32 t
    let (v,t) ← datum (← take [.word "yield"] t)
    let (more,t) ← pauses n (← take [.semi] t)
    return ((es,v)::more,t)

def mutatingKeys (iter : Option Changing) : Reader Feed := fun t => do
  if let some t := take [.word "*",.word "keys",.lp,.rp,.lc] t then
    if let some t := thrown t then return (.failingGenerator,t)
    let (steps,t) ← pauses 16 t
    return (.generator steps,t)
  let some source := iter | none
  let t ← take [.word "keys",.lp,.rp,.lc,.word "return",.word "mutatingIterator",
    .lp,.rp,.semi,.rc] t
  return (.changing source,t)

def compareAs (x expected : String) : Reader (List Datum) := fun t => do
  let (vs,t) ← array (← take [.word "const",.word expected,.eq] t)
  let t ← compareHead x (← take [.semi] t)
  return (vs,← take [.word expected,.rp,.semi] t)

def observe (out : String) : Reader Expected := fun t => do
  if let some (b,t) := boolResult out t then return (.bool b,t)
  let (vs,t) ← compareAs out "expectedCombined" t
  return (.array vs,t)

def mutation (t : Tokens) : Option Program := do
  let (xs,t) ← base "baseSet" t
  let (it,t) := match changing t with
    | some (c,t) => (some c,t)
    | none => (none,t)
  let t ← take [.word "const",.word "evilSetLike",.eq,.lc,.word "size",.colon] t
  let (n,t) ← number t
  let ((onGet,has),t) ← mutatingHas (← take [.comma] t)
  let (feed,t) ← mutatingKeys it t
  let t ← take [.comma,.rc,.semi] t
  let ((out,op),t) ← call "baseSet" "evilSetLike" t
  let (expected,t) ← observe out t
  let (after,[]) ← compareAs "baseSet" "expectedNewBase" t | none
  return ⟨{count := n,getHas := onGet,has := has,feed := feed},
    [⟨xs,op,expected,.live after⟩]⟩

end Read
end JsProof.Test262.KeyedEffects
