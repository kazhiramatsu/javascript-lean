import Test262GeneratorPause
import ObjectIteratorResult
import Test262GeneratorMetaRealm
import Test262Assert

/-!
Completion types distinguish abrupt exits from normal fallthrough. The value of a normal statement completion is unused in this generator-body grammar. Flow captures the pending completion at each yield. Unsupported control transfer never becomes a JavaScript throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmFinally
open Objects
open GeneratorMeta (V Store key num flag objectProto)
open GeneratorControl (Flow Trace drive)
open YieldDelegate (Request)

inductive Jump where
  | stop
  | again
  | named
  deriving Repr, Lean.ToExpr

inductive Signal where
  | normal
  | returned (v : V)
  | thrown (e : V)
  | jump (kind : Jump)

def Signal.overrideBy (r : Signal) : Signal → Signal
  | .normal => r
  | other => other

def Signal.loop : Signal → Signal
  | .jump .stop | .jump .again => .normal
  | other => other

def Signal.label : Signal → Signal
  | .jump .named => .normal
  | other => other

def Signal.caught : Signal → Signal
  | .thrown _ => .normal
  | other => other

def signal (q : Request) : Signal :=
  match q.method with
  | .next => .normal
  | .leave => .returned q.value
  | .raise => .thrown q.value

inductive Code where
  | skip
  | ret (n : Nat)
  | raise (n : Nat)
  | emit (n : Nat)
  | jump (kind : Jump)
  | seq (a b : Code)
  | recover (body : Code)
  | protect (body cleanup : Code)
  | once (body : Code)
  | label (body : Code)
  deriving Repr, Lean.ToExpr

-- Even unreachable branches must have valid jump targets.
def Code.valid (loop label : Bool) : Code → Bool
  | .jump .named => label
  | .jump _ => loop
  | .seq a b | .protect a b => a.valid loop label && b.valid loop label
  | .recover body => body.valid loop label
  | .once body => body.valid true label
  | .label body => !label && body.valid loop true
  | _ => true

inductive Op where
  | result (v : V)
  | unsupported

abbrev Tail := Signal → Flow Op

def stop : Tail
  | .normal => .stop .normal
  | .returned v => .stop (.returned v)
  | .thrown e => .stop (.thrown e)
  | .jump _ => .perform .unsupported (fun _ => .stop .normal)

def compile : Code → Tail → Flow Op
  | .skip,k => k .normal
  | .ret n,k => k (.returned (num n))
  | .raise n,k => k (.thrown (num n))
  | .emit n,k => .perform (.result (num n)) fun out =>
      .pause out (fun q => k (signal q))
  | .jump j,k => k (.jump j)
  | .seq a b,k => compile a fun r => match r with
    | .normal => compile b k
    | abrupt => k abrupt
  | .recover a,k => compile a fun r => k r.caught
  | .protect a b,k => compile a fun r => compile b fun end_ => k (r.overrideBy end_)
  | .once a,k => compile a fun r => k r.loop
  | .label a,k => compile a fun r => k r.label

def make (h : Store) (v : V) (done : Bool) := IteratorResult.create h objectProto v done

def host (h : Store) : Op → Option (V × Store)
  | .result v => some (.object (make h v false).1,(make h v false).2)
  | .unsupported => none

abbrev State := GeneratorPause.State Op Store
abbrev Answer := GeneratorPause.Reply Op Store

def start (h : Store) (c : Code) : State := ⟨.start (compile c stop),h⟩

def resume (s : State) (q : Request) : Flow Op :=
  match s.phase with
  | .paused k => k q
  | .start code => match q.method with
    | .next => code
    | _ => stop (signal q)
  | .closed => stop (signal q)

def invoke (s : State) (q : Request) : Option Answer :=
  drive host (resume s q) s.store >>= GeneratorPause.receive make

def Invoked (s : State) (q : Request) (out : Answer) : Prop :=
  ∃ r, Trace host (resume s q) s.store r ∧ GeneratorPause.receive make r = some out

theorem invoke_iff {s q out} : invoke s q = some out ↔ Invoked s q out := by
  constructor
  · intro ok
    obtain ⟨r,trace,ans⟩ := YieldDelegate.unpack ok
    exact ⟨_,GeneratorControl.drive_sound trace,ans⟩
  · rintro ⟨r,trace,ans⟩
    rw [invoke,trace.run]
    exact ans

theorem deterministic {s q a b} (left : Invoked s q a) (right : Invoked s q b) : a = b :=
  Option.some.inj ((invoke_iff.mpr left).symm.trans (invoke_iff.mpr right))

theorem usual (s : State) (v : V) :
    invoke s ⟨.next,v⟩ = GeneratorPause.invoke host make s v := by
  obtain ⟨phase,h⟩ := s
  cases phase <;> rfl

theorem frames {s q out} (seen : Invoked s q out) {i o} (old : s.store.node i = some o) :
    out.2.store.node i = some o := by
  obtain ⟨⟨last,h,events⟩,trace,got⟩ := seen
  have keep : ∀ {body : Flow Op} {fromH : Store} {r},
      Trace host body fromH r → fromH.node i = some o → r.state.node i = some o := by
    intro body fromH r tr
    induction tr with
    | stop | pause => exact fun prior => prior
    | @step h op v t out k did _ ih =>
      intro prior
      cases op with
      | unsupported => cases did
      | result item =>
        cases did
        exact ih (Heap.allocate_preserves prior _)
  have retained : h.node i = some o := keep trace old
  cases last with
  | suspended x _ =>
    cases x <;> cases got
    exact retained
  | stopped r =>
    cases r <;> cases got
    · exact Heap.allocate_preserves retained _
    · exact Heap.allocate_preserves retained _
    · exact retained

end JsProof.Test262.SmFinally
