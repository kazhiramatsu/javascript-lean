import Test262AsyncPromiseFinallyNotice

/-!
The cleanup registration emits the restore reaction. Adopting that child enqueues a separate assimilation job which allocates a fresh resolver pair for the same output promise. A then wrapper that drops the reject argument cannot forward a rejection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseFinally
open Async (Outcome)
open PromiseMethod (Pair World Segment Job Tag)

def File.cleanupResult : File → Async.Value
  | .reuse .. => .promise 1
  | _ => Async.undef

def adopted (s : State) (cap : Pair) : Application → Option State
  | .entered child => s.attempt cap (.fulfilled (.promise child.dest))
  | .denied e => s.attempt cap (.rejected e)

def cleanup (f : File) (s : State) (cap : Pair) (r : Outcome) : Option State := do
  let (source,t) ← promiseResolve (s.handler cap r 0) f.family f.cleanupResult
  let (application,u) ← register f t source (.recover r)
  adopted u cap application

def returned (s : State) (cap : Pair) (r : Outcome) : Option State :=
  if r.isRejection then s.attempt cap r else do
    let (id,t) ← immediate (s.handler cap r 1) .native .returned Async.unitResult
    t.attempt cap (.fulfilled (.promise id))

def dispatched (s : State) (target : Pair) : Application → Option State
  | .entered _ => some s
  | .denied e => s.attempt target (.rejected e)

def assimilate (f : File) (s : State) (dest id : Nat) : Option State := do
  let t := s.replace (s.world.log (.dispatch dest (.promise id))).issue
  let pair := s.world.pair dest
  let (application,u) ← register f t id (.forward pair)
  dispatched u pair application

def State.native (s : State) (j : Job) : Option State := do
  return s.replace (← PromiseMethod.handle s.world j)

def forward (f : File) (s : State) (cap child : Pair) (r : Outcome) : Option State :=
  if f.forwarded (.forward cap) == 1 && r.isRejection then
    s.attempt child r
  else s.native (.forward cap child,r)

inductive Task where
  | cleanup (cap : Pair) (r : Outcome)
  | returned (cap : Pair) (r : Outcome)
  | observer (cap : Pair) (r : Outcome)
  | assimilate (dest id : Nat)
  | forward (cap child : Pair) (r : Outcome)
  | native (j : Job)
  deriving Repr

def decode : Job → Option Task
  | (.reaction cap (.cleanup (.callback [])),r) => some (.cleanup cap r)
  | (.reaction cap (.thenPair (.callback []) .absent),r) => some (.returned cap r)
  | (.reaction cap (.thenPair .absent .absent),r) => some (.observer cap r)
  | (.reaction cap (.thenPair .done .done),r) => some (.native (.reaction cap (.thenPair .done .done),r))
  | (.restore cap saved,r) => some (.native (.restore cap saved,r))
  | (.assimilate dest (.promise id) .builtin,.fulfilled (.scalar .undef)) =>
    some (.assimilate dest id)
  | (.forward cap child,r) => some (.forward cap child r)
  | _ => none

def dispatch (f : File) (s : State) : Task → Option State
  | .cleanup cap r => cleanup f s cap r
  | .returned cap r => returned s cap r
  | .observer cap r => observer f s cap r
  | .assimilate dest id => assimilate f s dest id
  | .forward cap child r => forward f s cap child r
  | .native job => s.native job

def handle (f : File) (s : State) (j : Job) : Option State := decode j >>= dispatch f s

def pop (s : State) : State := s.replace (PromiseMethod.pop s.world)
def File.engine (f : File) : Reactions.Engine State Job :=
  ⟨fun s => s.world.tasks.queue,pop,handle f⟩

theorem dropped_rejection (s : State) (table : List Expected) (x y : Nat)
    (target child : Pair) (reason : Async.Value) :
    forward (.thunk false table x y) s target child (.rejected reason) =
      s.attempt child (.rejected reason) := rfl

theorem dispatch_error (s : State) (target : Pair) (reason : Async.Value) :
    dispatched s target (.denied reason) = s.attempt target (.rejected reason) := rfl

end JsProof.Test262.AsyncPromiseFinally
