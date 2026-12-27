import Test262AsyncPromiseCapabilityAbrupt
import Test262AsyncPromiseCapabilityRace

/-!
Counters are observable only after synchronous iteration and before the first callback. A self-resolution TypeError is freshly allocated with an intact prototype and no own constructor. For this value the constructor check agrees with the native TypeError ledger.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseCapability
open PromiseMethod (Pair World Segment Command Link Handler)
open Values (Text)

def count (field : String) (expected : Nat) : Command :=
  .assert (.same (.read field) (.literal (.number (Values.Number.ofNat expected))))

def notify : Command := .report PromiseMethod.undefined

def wrong (message : Text) : Handler := .callback [.report (.literal (.text message))]

def identityGuard (source : String) (message : Text) : Handler :=
  .callback [.unless (.strict .argument (.read source)) message,notify]

def File.listener : File → Option Link
  | .derived => none
  | .custom mismatch fail => some (.thenPair (identityGuard "value" mismatch) (wrong fail))
  | .self _ fail missing classError =>
    some (.thenPair (wrong fail) (.callback [
      .unless (.truth .argument) missing,.unless (.typeError .argument) classError,notify]))
  | .empty _ _ fail mismatch =>
    some (.thenPair (wrong fail) (identityGuard "thrown" mismatch))
  | .aborted _ total fail =>
    some (.thenPair (wrong fail) (.callback [
      .assert (.same (.read "thrown") .argument),count "callCount" total]))
  | .exhausted _ counts fail =>
    some (.thenPair (wrong fail) (.callback [
      count "nextCount" counts.next,count "returnCount" counts.returns,count "callCount" counts.calls]))

def File.readCounters (f : File) : Flow Unit := do
  let counters := (← snapshot).counts
  match f with
  | .exhausted .. =>
    reserve "nextCount" (PromiseMethod.number counters.next)
    reserve "returnCount" (PromiseMethod.number counters.returns)
    reserve "callCount" (PromiseMethod.number counters.calls)
  | .aborted .. => reserve "callCount" (PromiseMethod.number counters.calls)
  | _ => return ()

def connect (id : Nat) (link : Link) : Flow Pair := do
  let cap := (← snapshot).world.fresh
  nativeStep (fun w => PromiseMethod.connect w id link) Segment.connect
  return cap

def observe (f : File) (input : Pair) : Flow Target := do
  f.readCounters
  let some link := f.listener | unavailable
  let child ← connect input.dest link
  let final ← if f.chained then connect child.dest (.thenPair .done .done) else pure child
  record (.observe input.dest (.promise final.dest))
  return ⟨input,.promise final.dest⟩

end JsProof.Test262.AsyncPromiseCapability
