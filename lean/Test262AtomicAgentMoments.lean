import Test262AtomicAgent

/-!
Observation points for the two immediate mismatch reports. A worker store or wait runs as the argument of its own report. Neither successful read can move after its corresponding send.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)

/-- Count only the worker's successful increment and its data calls.
Each send records the count reached immediately before that call.
The final entry belongs to the worker's leaving hook. -/
def moments (count : Nat) (rs : List Record) : List Event → List Nat
  | [] => []
  | .announce :: es => moments (count+1) rs es
  | .send _ :: es =>
    match rs with
    | [] => count :: moments count [] es
    | _::tail => (count+1) :: moments (count+1) tail es
  | .leave :: es => count :: moments count rs es
  | _ :: es => moments count rs es

def expected (count : Nat) (rs : List Record) : List Text → List Nat
  | [] => [count]
  | _::tail =>
    match rs with
    | [] => count :: expected count [] tail
    | _::more => (count+1) :: expected (count+1) more tail

def prediction (s : Mail) (count : Nat) (rs : List Record) :=
  if s.left then [] else expected (if s.active then count else count+1) rs s.future

theorem precise (walk : Steps s es t) (valid : Accounted messages s) (done : Finished t)
    (count : Nat) (rs : List Record) : moments count rs es = prediction s count rs := by
  induction walk generalizing count rs with
  | done => rw [prediction,done.exited]; rfl
  | cons step tail ih =>
    have more := ih (step.preserves valid) done
    cases step with
    | spin | see | miss | take => exact more _ _
    | announce off =>
      rw [moments,more,prediction,prediction,off]
      rfl
    | send on active rest =>
      cases rs <;> rw [moments] <;>
        rw [more,prediction,prediction] <;> dsimp only <;>
        rw [on,active,rest] <;> rfl
    | leave on active noMore =>
      rw [moments,more,prediction,prediction,on,active,noMore]
      rfl

theorem worker_order (walk : Steps (initial messages) trace last) (done : Finished last)
    (rs : List Record) : moments 0 rs trace = expected 1 rs messages :=
  precise walk (initial_ok _) done _ _

theorem fractional_order (walk : Steps (initial twoMismatches.messages) trace last)
    (done : Finished last) : moments 0 reads trace = [2,3,3] :=
  worker_order walk done reads

theorem stored_order (v : View) (walk : Steps (initial (writeReport v).messages) trace last)
    (done : Finished last) : moments 0 (fill v) trace = [2,3,3] :=
  worker_order walk done (fill v)

end JsProof.Test262.AtomicAgent
