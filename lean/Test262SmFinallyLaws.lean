import Test262SmFinallyControl

/-!
An ordinary resumption restores an old pending return. Throw and return can override it at the suspension point, while a recovered throw and a locally handled jump preserve it. No path re-enters a completed activation.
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

def parked (h : Store) (v : V) (k : Tail) : Answer :=
  let (j,t) := make h v false
  (.normal j,⟨.paused (fun q => k (signal q)),t⟩)

theorem suspend (n : Nat) (k : Tail) (h : Store) :
    invoke ⟨.start (compile (.emit n) k),h⟩ ⟨.next,.undef⟩ =
      some (parked h (num n) k) ∧
    IteratorResult.Created h objectProto (num n) false (make h (num n) false).1
      (make h (num n) false).2 := ⟨rfl,IteratorResult.created ..⟩

theorem reenter (h : Store) (v : V) (k : Tail) (q : Request) :
    resume (parked h v k).2 q = k (signal q) := rfl

def delayed (old : V) : Tail := fun done => stop ((Signal.returned old).overrideBy done)

theorem pending_return (h : Store) (a b : Nat) (ignored : V) :
    invoke (start h (.protect (.ret a) (.emit b))) ⟨.next,ignored⟩ =
      some (parked h (num b) (delayed (num a))) := rfl

theorem pending_next (h : Store) (old v input : V) :
    invoke (parked h v (delayed old)).2 ⟨.next,input⟩ =
      some (GeneratorPause.complete make (make h v false).2 old) := rfl

theorem pending_throw (h : Store) (old v reason : V) :
    invoke (parked h v (delayed old)).2 ⟨.raise,reason⟩ =
      some (.throwValue reason,⟨.closed,(make h v false).2⟩) := rfl

theorem pending_replaced (h : Store) (old v newer : V) :
    invoke (parked h v (delayed old)).2 ⟨.leave,newer⟩ =
      some (GeneratorPause.complete make (make h v false).2 newer) := rfl

theorem caught_restores (h : Store) (a b : Nat) (reason : V) :
    let s := start h (.protect (.ret a) (.recover (.emit b)))
    ((invoke s ⟨.next,.undef⟩) >>= fun out => invoke out.2 ⟨.raise,reason⟩) =
      some (GeneratorPause.complete make (make h (num b) false).2 (num a)) := rfl

def diverted (kind : Jump) (n : Nat) :=
  let body := Code.protect (.ret n) (.jump kind)
  match kind with
  | .named => Code.label body
  | _ => .once body

theorem handled (kind : Jump) (n : Nat) (k : Tail) :
    compile (diverted kind n) k = k .normal := by cases kind <;> rfl

theorem nested (kind : Jump) (old replacement : Nat) (k : Tail) :
    compile (.protect (.ret old) (diverted kind replacement)) k =
      k (.returned (num old)) := by
  change compile (diverted kind replacement)
    (fun v => k ((Signal.returned (num old)).overrideBy v)) = _
  rw [handled]
  rfl

theorem externally_restored (h : Store) (kind : Jump) (v n : Nat) (sent : V) :
    let s := start h (.protect (.emit v) (diverted kind n))
    (invoke s ⟨.next,.undef⟩ >>= fun out => invoke out.2 ⟨.leave,sent⟩) =
      some (GeneratorPause.complete make (make h (num v) false).2 sent) := by
  cases kind <;> rfl

theorem closed (h : Store) (r : V) :
    invoke ⟨.closed,h⟩ ⟨.next,r⟩ = some (GeneratorPause.complete make h .undef) ∧
    invoke ⟨.closed,h⟩ ⟨.leave,r⟩ = some (GeneratorPause.complete make h r) ∧
    invoke ⟨.closed,h⟩ ⟨.raise,r⟩ = some (.throwValue r,⟨.closed,h⟩) :=
  ⟨rfl,rfl,rfl⟩

end JsProof.Test262.SmFinally
