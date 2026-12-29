import Test262IteratorJoinLiteral

/-!
Read every assertion and observation. In particular a failed
coercion can be observed both through its error constructor and
through the counter or a getter flag. No implicit assignments or
arbitrary callbacks are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorJoin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open KeyedTable.Read (Reader take datum label word)
open IteratorStream.Read (list)

def invoke (cv : Conversion) : Reader Item := fun t => do
  let t ← take [.word "Iterator",.dot,.word "prototype",.dot,.word "join",.dot,
    .word "call",.lp,.word "it"] t
  if let some u := take [.rp] t then return (.primitive .undef,u)
  let name := match cv with
    | .logged .. => "separator"
    | .raises => "throwy"
    | _ => ""
  let (v,t) ← item name (← take [.comma] t)
  return (v,← take [.rp] t)

def outcome (cv : Conversion) : Reader Action := fun t => do
  if let some u := same t then
    let (v,t) ← invoke cv u
    let (s,t) ← string (← take [.comma] t)
    return (.join .direct v (.text s),← endCheck t)
  let (expected,t) ← if let some u := throwing "Test262Error" t
    then some (Expected.testError,u)
    else do some (Expected.typeError,← throwing "TypeError" t)
  let (v,t) ← invoke cv t
  return (.join .direct v expected,← endCheck (← take [.semi,.rc] t))

def calledCount (t : Tokens) : Option (Action × Tokens) := do
  let (n,t) ← nat (← take [.word "calledNextCount",.comma] (← same t))
  return (.counter n,← endCheck t)

def sameFlag (name : String) (f : Flag) (t : Tokens) : Option (Action × Tokens) := do
  let (.flag b,t) ← datum (← take [.word name,.comma] (← same t)) | none
  return (.flag f b,← endCheck t)

def nextObservation (logic : Next) (t : Tokens) : Option (List Action × Tokens) := do
  let (action,t) ← match logic with
    | .getter => sameFlag "gotNext" .gotNext t
    | .count .. | .sequence .. => calledCount t
    | _ => return ([],t)
  return ([action],t)

def closeObservation (finish : Finalizer) (t : Tokens) : Option (Action × Tokens) := do
  match finish with
  | .get => sameFlag "gotReturn" .gotReturn t
  | .call =>
    return (.flag .calledReturn true,← take [.word "assert",.lp,.word "calledReturn",.rp,.semi] t)
  | .missing =>
    let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word "effects",.comma] t
    let (xs,t) ← list string t
    return (.effects xs,← endCheck t)

def script (t : Tokens) : Option Program := do
  let (cv,t) ← coercible t
  let (src,t) ← source cv t
  let (result,t) ← outcome cv t
  let (observations,t) ← nextObservation src.next t
  let (close,[]) ← closeObservation src.finish t | none
  return ⟨.object src,cv,result::(observations ++ [close])⟩
end Read

def parse (t : Tokens) : Option Program :=
  if (Read.declaration "it" t).isSome then Read.borrow t
  else if (Read.declaration "called" t).isSome || (Read.same t).isSome then Read.arrays t
  else Read.script t
end JsProof.Test262.IteratorJoin
