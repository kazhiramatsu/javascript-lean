import FlowAsyncGenSteps

/-! Primitive promise operations and result allocation shared by
    pulls, request replies, observer jobs and iterator closure. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncGenComposition
open AsyncGen
open Flow (Runs)

variable {p : AsyncGen.Program} {s t u : World} {sys : System}
  {j : Job} {jobs : List Job}

def settle (id : Nat) (out : Async.Outcome) : Action :=
  step fun w => w.settle id out

def subscribe (id : Nat) (k : Tag) : Action :=
  step fun w => w.subscribe id k

def allocate (next : Action) : Action := .read fun w => .write w.alloc next

def reject (id : Nat) (fault : Fault) : Action :=
  .read fun w =>
    let obj := w.nextObject
    let reason := if fault == .testError then Async.Value.testError obj else .object obj
    .write {w with nextObject := obj+1, faults := (obj,fault)::w.faults}
      (settle id (.rejected reason))

def result (v : Async.Value) (done : Bool) (next : Action) : Action :=
  .read fun w => .write (w.iterResult v done) next

theorem settle_exact (id : Nat) (out : Async.Outcome) :
    Exact (settle id out) s (s.settle id out) :=
  Exact.step _

theorem subscribe_exact (id : Nat) (k : Tag) :
    Exact (subscribe id k) s (s.subscribe id k) :=
  Exact.step _

theorem allocate_exact {code : Action} {out : Option World} (ok : Exact code s.alloc out) :
    Exact (allocate code) s out :=
  Exact.read (Exact.write ok)

theorem reject_exact (id : Nat) (fault : Fault) :
    Exact (reject id fault) s (s.reject id fault) := by
  apply Exact.read
  apply Exact.write
  exact settle_exact _ _

theorem result_exact {v : Async.Value} {done : Bool} {code : Action} {out : Option World}
    (ok : Exact code (s.iterResult v done) out) : Exact (result v done code) s out :=
  Exact.read (Exact.write ok)

end JsProof.Test262.AsyncGenComposition
