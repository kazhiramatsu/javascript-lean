import Test262YieldRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.Yielding
open Write

open Destructuring.Read

def parse (ts : Tokens) : Option Task := do
  let (init,rest) ← Decode.declarations (ts.length+1) ts
  guard (init.all Read.supported)
  let (call,tail) ← Read.named rest <|> Read.immediate rest
  let iter := call.storage
  if let some name := call.name then guard (Read.occurrences name ts == 2)
  let stores := (init.filter (Read.bare iter)).length
  guard ((if call.declare then stores == 0 else stores == 1) &&
    Read.occurrences iter ts == 3 + stores)
  guard (Read.occurrences "yield" ts == 1 &&
         Read.occurrences "arguments" ts == argumentCaptures init &&
         Read.occurrences "eval" ts == 0)
  let init := if call.declare then init ++ [.reserve iter] else init
  let (first,tail) ← Read.first iter tail
  let (between,tail) ← Decode.observations (tail.length+1) tail
  let (expected,more) := outer tail
  let dest := Read.destination more
  if expected.isSome then guard dest.isNone
  let (req,tail) ← Read.second iter ((dest.map Prod.snd).getD more)
  if expected.isSome then
    let .leave _ := req | none
  let tail ← if expected.isSome then errorEnd tail else some tail
  let (after,[]) ← Read.outcomes (tail.length+1) tail | none
  guard ((ownDecls between ++ ownDecls after).isEmpty && (!after.isEmpty || expected.isSome))
  let setup := match dest with
    | some ((x,true),_) => init ++ [.reserve x]
    | _ => init
  return ⟨setup,call.name,iter,call.program,first,between,req,dest.map (fun p => p.1.1),expected,after⟩

end JsProof.Test262.Destructuring.Yielding
