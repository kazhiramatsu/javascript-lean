import Test262PromiseTailRegister

/-!
A species mismatch at PromiseResolve requires a fresh intermediate promise. Adoption of its reaction result issues a second assimilation job. The sibling handler updates its selected counter before normal return or creation of a fresh Error. Both go through the original child's resolving pair.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseTail
open PromiseMethod (Job Pair)
open Async (Outcome)
open AsyncPromiseFinally (immediate)

def cleanup (s : State) (cap : Pair) (old : Outcome) (rejected : Bool) : Option State := do
  let captured ← s.saved
  let (sub,t) ← immediate (s.core.handler cap old 0) .subclass
    (if rejected then .reject else .resolve) (Async.outcome rejected Async.undef)
  let (p,u) ← resolveFrom (s.withCore t) captured sub
  let (restored,v) ← register u p (.inherit (.recover old))
  let world ← v.core.attempt cap (.fulfilled (.promise restored.dest))
  return v.withCore world

def assimilate (s : State) (dest id : Nat) : Option State := do
  let t := s.core.replace (s.world.log (.dispatch dest (.promise id))).issue
  let (_,result) ← register (s.withCore t) id (.inherit (.forward (s.world.pair dest)))
  return result

def recover (s : State) (j : Job) : Option State := do
  return s.withCore (← s.core.native j)

def bumped (s : State) (op : Increment) : Outcome × State :=
  let t := {s with counts := s.counts.bump op.rejectedCounter}
  if op.abrupt then
    let id := t.world.nextObject
    let core := t.core.replace {t.world with nextObject := id+1}
    (.rejected (.object id), {t with core, errors := t.errors ++ [id]})
  else (Async.unitResult,t)

theorem throw_effect (s : State) (which : Bool) :
    let p := bumped s ⟨which,true⟩
    p.1 = .rejected (.object s.world.nextObject) ∧
    p.2.world.nextObject = s.world.nextObject + 1 ∧
    p.2.errors = s.errors ++ [s.world.nextObject] ∧
    p.2.counts.read which = s.counts.read which + 1 ∧
    p.2.counts.read (!which) = s.counts.read (!which) :=
  ⟨rfl,rfl,rfl,count_effect s.counts which⟩

def respond (s : State) (cap : Pair) (action : Increment) : Option State := do
  let (out,t) := bumped s action
  return t.withCore (← t.core.attempt cap out)

def observe (s : State) (cap : Pair) (notice : Notice) : Option State := do
  let signal := notice.signal s.counts
  return s.withCore (← s.core.report signal cap)

def Siblings.action (b : Siblings) (r : Outcome) :=
  if r.isRejection then b.no else b.yes

def Siblings.observation (b : Siblings) (r : Outcome) :=
  if r.isRejection then b.rejected else b.resolved

def sibling (s : State) (b : Siblings) (cap : Pair) (r : Outcome) : Option State := do
  let second ← PromiseMethod.lookup cap.dest s.observers
  let t := s.withCore (s.core.handler cap r 1)
  if second then observe t cap (b.observation r) else respond t cap (b.action r)

inductive Action where
  | cleanup (cap : Pair) (r : Outcome)
  | assimilate (dest id : Nat)
  | sibling (cap : Pair) (r : Outcome)
  | native (j : Job)

def decode : Job → Option Action
  | (.reaction cap (.cleanup (.callback [])),r) => some (.cleanup cap r)
  | (.assimilate dest (.promise id) .builtin,.fulfilled (.scalar .undef)) => some (.assimilate dest id)
  | (.reaction cap (.thenPair (.callback []) (.callback [])),r) => some (.sibling cap r)
  | (.restore cap saved,r) => some (.native (.restore cap saved,r))
  | (.forward target ignored,r) => some (.native (.forward target ignored,r))
  | _ => none

def dispatch (f : File) (s : State) : Action → Option State
  | .cleanup cap orig => match f with
    | .cleanup _ r _ => cleanup s cap orig r
    | _ => none
  | .sibling cap r => match f with
    | .siblings _ b => sibling s b cap r
    | _ => none
  | .assimilate dest id => assimilate s dest id
  | .native j => recover s j

def File.withoutTests : File → File
  | .cleanup initial final _ => .cleanup initial final []
  | f => f

def handle (f : File) (s : State) (j : Job) := decode j >>= dispatch f s
def pop (s : State) := s.withCore (AsyncPromiseFinally.pop s.core)
def File.engine (f : File) : Reactions.Engine State Job :=
  ⟨fun s => s.world.tasks.queue,pop,handle f.withoutTests⟩

end JsProof.Test262.PromiseTail
