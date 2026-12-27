import Test262AsyncReturnedEffects

/-!
The intermediate states are proposals. The two Step fields verify the actual queue and transition, so the default in stateOf cannot hide a failed transition. An adoption is a pair of distinct jobs, one for the thenable dispatch and one for the reaction with fresh resolving functions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open PromiseMethod (Pair Job Link)
open Async (Outcome)

structure Step (c : Client) (s : State) (j : Job) (t : State) : Prop where
  queue : s.world.tasks.queue = [j]
  next : c.handle (pop s) j = some t

theorem Step.join {c : Client} {s t last : State} {j : Job} {js : List Job}
    (h : Step c s j t) (rest : Reactions.Runs c.engine t js last) :
    Reactions.Runs c.engine s (j :: js) last :=
  .next h.queue h.next rest

def stateOf (actual : Option State) : State := actual.getD {world := {}}

theorem state_of {actual : Option State} (ok : actual.isSome = true) :
    actual = some (stateOf actual) := by
  cases actual with
  | none => cases ok
  | some _ => rfl

def Seed.ready (seed : Seed) := stateOf seed.launch

theorem Seed.launched (seed : Seed) : seed.launch = some seed.ready := by
  cases seed with
  | denied => rfl
  | selected relay fn => cases relay <;> rfl

def State.native (s : State) (j : Job) : State := stateOf ((pop s).apply j)

structure Adoption where
  source : Nat
  destination : Pair
  ignored : Pair

def Adoption.dispatch (a : Adoption) :=
  PromiseMethod.deferredJob a.destination.dest (.promise a.source) .builtin

def Adoption.resolve (a : Adoption) (r : Outcome) : Job :=
  (.forward a.destination a.ignored,r)

def Adoption.sent (a : Adoption) (s : State) := s.native a.dispatch

def Adoption.delivered (a : Adoption) (s : State) (r : Outcome) :=
  (a.sent s).native (a.resolve r)

structure Adoption.Valid (a : Adoption) (c : Client) (s : State) (r : Outcome) : Prop where
  deferred : Step c s a.dispatch (a.sent s)
  forwarded : Step c (a.sent s) (a.resolve r) (a.delivered s r)

theorem Adoption.Valid.join {a : Adoption} {c : Client} {s last : State}
    {r : Outcome} {js : List Job} (h : a.Valid c s r)
    (rest : Reactions.Runs c.engine (a.delivered s r) js last) :
    Reactions.Runs c.engine s (a.dispatch :: a.resolve r :: js) last :=
  h.deferred.join (h.forwarded.join rest)

def reaction (n : Nat) (link : Link) (r : Outcome) : Job := (.reaction ⟨n,n⟩ link,r)

def wrapper : Adoption := ⟨1,⟨0,5⟩,⟨5,6⟩⟩

def callbackAdoption (relay : Bool) : Adoption :=
  if relay then ⟨6,⟨2,8⟩,⟨7,9⟩⟩ else ⟨4,⟨1,5⟩,⟨5,6⟩⟩

def target (relay : Bool) : Nat := if relay then 2 else 1

def entryJob (relay : Bool) := reaction (target relay) continuation functionResult

def secondJob (relay : Bool) (v : Values.Datum) :=
  reaction (target relay + 1) continuation (.fulfilled (.scalar v))

def Verdict.outcome : Verdict → Outcome
  | .passed => Async.unitResult
  | _ => .rejected (.testError 1)

def terminalJob (relay : Bool) (verdict : Verdict) :=
  reaction (target relay + 2) notify verdict.outcome

end JsProof.Test262.AsyncReturned
