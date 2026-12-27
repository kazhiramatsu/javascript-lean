import Test262AsyncYieldMethodQueue

/-!
Client-side sequencing and assimilation. A native Promise used as an Await operand is reused. A Promise returned by a reaction goes through a deferred thenable job followed by forwarding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldMethod
open GeneratorMeta (V num ascii)

/-- Reserve disjoint slots for the capabilities used later in the
script. Reservation does not attach handlers or create reactions ahead
of time. The inner Promise has object identity 4 and private slot 3. -/
def reserve : Form → Ops
  | .caught .next => [.alloc,.alloc,.alloc]
  | .caught _ => [.alloc,.alloc,.alloc,.alloc,.alloc,.alloc]
  | .rawPromise => [.alloc,.alloc,.alloc,.alloc,
      .settle 3 (.fulfilled (.scalar (.text (ascii "unwrapped value"))))]
  | .missingReturn | .nullReturn | .nullThrow => [.alloc,.alloc,.alloc,.alloc,.alloc]
  | .emptyArray => [.alloc,.alloc,.alloc]

def attach : Form → Ops
  | .caught .next | .rawPromise => [.on 0 (.check 1),.on 1 (.signal 2)]
  | .caught _ => [.on 0 .enter,.on 1 .passthrough]
  | .missingReturn | .nullReturn => [.on 0 .enter,.on 1 (.signal 2)]
  | .nullThrow => [.on 0 .enter,.on 1 (.check 2),.on 2 (.signal 3)]
  | .emptyArray => [.on 0 .emptyDone]

def runArray (fresh : Nat) : Batch := do
  let h ← (install []).bind acquire
  return ({heap := h},awaitValue fresh undef .wrap ++ [.on 2 .adapter])

def launch (f : Form) : Batch := do
  let allocation := reserve f
  let fresh := nextSlot 0 allocation
  let h := realm f
  let (s,ops) ← match f with
    | .emptyArray => runArray fresh
    | _ => transfer {heap := h} fresh 0 (start h)
  return (s,allocation ++ ops ++ attach f)

/-- Supplying a return argument always awaits it, including undefined.
A throw request resumes immediately. The catch on the outer observer
does not supply a fulfillment handler. -/
def caughtLater (op : Method) (fresh : Nat) (s : State) : Batch := do
  let (st,ops) ← match op with
    | .next => none
    | .leave => some (s,awaitValue fresh undef (.unwrapped 3))
    | .raise => transfer s fresh 3 (issue s.heap .raise .undef)
  return (st,ops ++ [.on 3 (.check 4),.on 4 (.signal 5),.settle 1 unit])

/-- The promise produced by Promise.resolve(2).then(() => 3) is
pending when AsyncGeneratorUnwrapYieldResumption subscribes to it.
The intrinsic Promise constructor can reuse this same promise. -/
def inputOps (fresh : Nat) (nativePromise : Bool) : Ops :=
  if nativePromise then
    [.alloc,.settle fresh (.fulfilled (.scalar (.number (.ofNat 2)))),
      .alloc,.on fresh (.convert (fresh+1)),.on (fresh+1) (.unwrapped 3)]
  else awaitValue fresh (.scalar (.number (.ofNat 2))) (.unwrapped 3)

def returned (fresh : Nat) (nativePromise : Bool) (s : State) : Batch :=
  let args := inputOps fresh nativePromise
  some (s,args ++ [.on 3 (.check 4)] ++ adopt (nextSlot fresh args) 4 1)

def rejected (fresh : Nat) (s : State) : Batch := do
  let (t,ops) ← transfer s fresh 4 (issue s.heap .raise .undef)
  return (t,ops ++ adopt (nextSlot fresh ops) 4 1)

def enter (f : Form) (fresh : Nat) (s : State) (v : Async.Value) : Batch := do
  guard (v.same (packet 0))
  match f with
  | .caught op => caughtLater op fresh s
  | .nullReturn => returned fresh false s
  | .missingReturn => returned fresh true s
  | .nullThrow => rejected fresh s
  | _ => none

def relay (s : State) (fresh source target : Nat) : Batch :=
  some (s,[.alloc,.on source (.forward target fresh)])

def forward (s : State) (target child : Nat) (r : Async.Outcome) : Batch :=
  some (s,[.settle target r,.settle child unit])

theorem reject_then_adopt (prior : List Event) (fresh : Nat) :
    rejected fresh {heap := realm .nullThrow prior} =
      some ({heap := realm .nullThrow (prior ++ [.getThrow,.close,.getReturn]),
             replies := [.failure protocolError]},
        [.settle 4 (.rejected (.object 5))] ++ adopt fresh 4 1) := by
  unfold rejected transfer
  rw [null_throw]
  rfl

end JsProof.Test262.AsyncYieldMethod
