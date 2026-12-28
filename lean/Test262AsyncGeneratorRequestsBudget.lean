import Test262PromiseSites
import Test262AsyncGeneratorRequestsReact

/-!
The driver records every job, including default promise forwarding and the hidden await continuations. Acceptance requires each declared reaction site exactly once. This is an additional operational guarantee. No order of the sites is prescribed. Neither the job handler nor the underlying queue consumes a counter or a list of allowed sites.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests
abbrev extract := @PromiseSites.extract Site inferInstance
abbrev covered := @PromiseSites.covered Site inferInstance

theorem extracted {x : Site} {xs ys : List Site} (found : extract x xs = some ys) :
    List.Perm (x :: ys) xs := PromiseSites.extracted found

theorem covered_order {actual declared : List Site} (ok : covered actual declared = true) :
    List.Perm actual declared := PromiseSites.covered_order ok

structure State where
  actor : Actor
  history : List Site := []
  deriving Repr

abbrev World := AsyncEdge.World Tag State

def launch (p : Program) : State × Ops := (⟨p.start.1,[]⟩,p.start.2)

def advance (fresh : Nat) (s : State) (j : Job) : Option (State × Ops) := do
  let (next,ops) ← dispatch fresh s.actor j
  return (⟨next,s.history ++ [site j]⟩,ops)

def Program.accept (p : Program) (s : State) : Bool :=
  passed s.actor.log.witnesses && decide (s.actor.log.reports = [Async.undef]) &&
  s.actor.log.waiting.isEmpty && s.actor.stream.buffer.pending.isEmpty &&
  !s.actor.stream.executing && s.actor.stream.code.isEmpty && covered s.history p.sites

def Program.driver (p : Program) : AsyncEdge.Driver Tag State :=
  ⟨some (launch p),advance,p.accept⟩

def Program.Passes (p : Program) := p.driver.Passes

def Program.check (p : Program) := p.driver.check p.sites.length

end JsProof.Test262.AsyncGeneratorRequests
