import Test262PromiseBarrierCheck

/-!
Synchronous algorithm for identity promiseResolve and inline then. The stable positional index is assigned before entering then. The live-loop sentinel is released only after the iterator reports done. A final throw by the custom allSettled resolver then calls reject. For any, exhaustion creates a thrown AggregateError inside the algorithm, while a later element completion directly invokes reject. An unsupported callback is never converted into a user exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBarrier
def customBody : PromiseExecutor.Body := [.invoke (.both .callback .callback)]

theorem granted : PromiseExecutor.Evaluate {} customBody (PromiseExecutor.runBody {} customBody) ∧
    (PromiseExecutor.runBody {} customBody).error = none ∧
    (PromiseExecutor.runBody {} customBody).state.cells = ⟨.callback,.callback⟩ :=
  ⟨PromiseExecutor.runBody_evaluates _ _,rfl,rfl⟩

def File.payload (f : File) (ys : List Answer) : Payload :=
  match f.handler,f.method with
  | .abrupt,_ => .testError
  | _,.all => .array (ys.map Answer.value)
  | _,.settled => .settled ys
  | _,.any => .aggregate (ys.map Answer.value)
  | _,.race => .testError

def Change.closing : Change → Bool
  | .close => true
  | _ => false

def File.channel (f : File) (change : Change) : Channel :=
  if change.closing then
    match f.handler,f.method with
    | .abrupt,_ => .resolveThrow
    | _,.any => .aggregateThrow
    | _,_ => .normalExit
  else .afterReturn

def File.reject (f : File) : Bool :=
  match f.handler,f.method with
  | .abrupt,_ | _,.any => true
  | _,_ => false

def File.payment (f : File) (c : Change) (ys : List Answer) : Receipt :=
  ⟨f.channel c,f.reject,f.payload ys⟩

def Handler.accept : Handler → Receipt → Option (Save × List Observation)
  | .inspect reject save checks,r =>
    if reject == r.reject then
      match r.payload with
      | .array _ | .settled _ | .aggregate _ => some (save,checks)
      | _ => none
    else none
  | .sequence reject,⟨.direct,b,.direct (.number _)⟩ =>
    if reject == b then some (.none,[]) else none
  | .abrupt,⟨.resolveThrow,true,.testError⟩ => some (.none,[.expectedError])
  | _,_ => none

def World.credited (w : World) (r : Receipt) (save : Save) : World :=
  let logged := w.log (.deliver r)
  let added := {logged with received := r :: w.received}
  match save with
  | .valuesArray => {added with savedValues := some r.payload}
  | .error | .errorArray => {added with savedError := some r.payload}
  | .none => added

def World.deliver (w : World) (f : File) (r : Receipt) : Option World := do
  let (save,checks) ← f.handler.accept r
  (w.credited r save).verify f.method (some r.payload) checks

def World.prepare (w : World) (r : Receipt) : World :=
  match r.channel with
  | .resolveThrow => w.log .failedResolve
  | _ => w

def World.onSignal (w : World) (f : File) (c : Change) : Signal → Option World
  | .wait | .duplicate => some w
  | .publish ys =>
    let r := f.payment c ys
    (w.prepare r).deliver f r

inductive Reply where
  | undef | marker
  deriving Repr, DecidableEq

def File.reply (f : File) (c : Change) : Signal → Reply
  | .wait | .duplicate => .undef
  | .publish _ =>
    match f.channel c with
    | .resolveThrow => .marker
    | _ => .undef

def World.trigger (w : World) (f : File) (c : Change) : Option (World × Reply) := do
  let (p,s) ← w.progress.advance c
  let t ← World.onSignal {w with progress := p} f c s
  return (t,f.reply c s)

def World.change (w : World) (f : File) (c : Change) : Option World :=
  (w.trigger f c).map Prod.fst

def World.invoke (w : World) (f : File) (fn : Callback) (value : Atom) : Option (World × Reply) := do
  let before := w.log (.invoke fn value)
  match fn with
  | .element i r => before.trigger f (.set i ⟨r,value⟩)
  | .direct reject =>
    let t ← before.deliver f ⟨.direct,reject,.direct value⟩
    return (t,.undef)

def World.step (w : World) (f : File) : Command → Option World
  | .observe check => w.verify f.method none [check]
  | .increment second =>
    if second then some {w with second := w.second+1} else some {w with first := w.first+1}
  | .save x reject => do
    let fn ← w.get f.method (.current reject)
    return {w with saved := (x,fn) :: w.saved}
  | .call target value checkUndefined => do
    let fn ← w.get f.method target
    let (t,result) ← w.invoke f fn value
    if checkUndefined then
      guard (result = .undef)
      return {t with assertions := t.assertions + 1}
    return t

def commands (f : File) : List Command → World → Option World
  | [],w => some w
  | x :: xs,w => w.step f x >>= commands f xs

def World.adjust (w : World) (f : File) (c : Change) : Option World :=
  if f.method.aggregate then w.change f c else some w

def World.pull (w : World) (f : File) : Option World := do
  let step := (w.log (.next w.cursor)).log (.identity w.cursor)
  let p ← step.adjust f .reserve
  return {p.log (.thenCall w.cursor) with localIndex := some w.cursor, cursor := w.cursor + 1}

def World.exitLoop (w : World) (f : File) : Option World := do
  let exhausted := w.log .done
  let t ← exhausted.adjust f .close
  return t.log .returned

def iterate (f : File) : List (List Command) → World → Option World
  | [],w => w.exitLoop f
  | item :: items,w => do
    let p ← w.pull f
    let q ← commands f item p
    iterate f items {q with localIndex := none}

def World.construct (w : World) : World :=
  (((w.log .enter).log .provide).log .read).log .iterator

def File.execute (f : File) : Option World := do
  let prepared ← World.verify {} f.method none f.before
  let t ← iterate f f.items prepared.construct
  commands f f.after t

end JsProof.Test262.PromiseBarrier
