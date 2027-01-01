import FlowBufferAttemptReport
import FlowLinearSweep
import Test262BufferBoundary

/-!
Resolve and read the reference before calling grow. A missing
identifier cannot execute the growth plan. A separate named control
demonstrates that the registered receiver would call the method once.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferBoundaryComposition
open Values Objects Objects.Buffers Objects.Buffers.Attempt Flow.Linear Flow.Linear.Sample
open BufferBoundary LinearSweep
open BufferAttemptComposition (attemptPlan attempt_eq)
variable {p : BufferBoundary.Program} {strict resources : Bool} {b : Init}
  {n : Option Nat} {e : Nat} {r : BufferBoundary.Result} {pair : BufferBoundary.Pair}


open Objects.Compound.Env (Record resolve read)

def reference (s : Bool) (name : String) : Code Unit (Outcome Unit (Record × Objects.Value)) :=
  let c := context s name
  fetch (resolve c environment scope) fun value =>
    fetch (value.bind fun binding t => read c t binding) .done

theorem reference_eq (s : Bool) (name : String) :
    Query.eval (reference s name) = getValue s name := by
  rw [reference,getValue]
  dsimp only
  rw [Query.lookup]
  cases resolve (context s name) environment scope with
  | none => rfl
  | some _ => exact Query.read _

def invoke (old cap n : Nat) :
    Outcome Unit (Record × Objects.Value) → Code Unit Growth
  | (.throwValue _,_) => .done ⟨.missing,0,old⟩
  | (.normal (_, .object 1),_) =>
    (attemptPlan .grow (some (.shared old (some cap))) (.number (.ofNat n))).bind fun report =>
      fetch (resulting old report.phase.status) .done
  | _ => .blocked "unexpected global receiver"

def dispatch (s : Bool) (name : String) (old cap n : Nat) :=
  (reference s name).bind (invoke old cap n)

theorem dispatch_eq (s : Bool) (name : String) (old cap n : Nat) :
    Query.eval (dispatch s name old cap n) = evaluate s name old cap n := by
  rw [dispatch,Query.bind,reference_eq,evaluate]
  cases getValue s name with
  | none => rfl
  | some pair =>
    obtain ⟨out,t⟩ := pair
    cases out with
    | throwValue | typeError => rfl
    | normal value =>
      obtain ⟨record,v⟩ := value
      cases v with
      | primitive | symbol => rfl
      | object i =>
        cases i with
        | zero => rfl
        | succ i =>
          cases i with
          | succ => rfl
          | zero =>
            change Query.eval ((attemptPlan .grow (some (.shared old (some cap)))
              (.number (.ofNat n))).bind fun report =>
              fetch (resulting old report.phase.status) .done) =
              (attempt .grow (some (.shared old (some cap))) (.number (.ofNat n))).bind
                fun report => resulting old report.phase.status
            rw [Query.bind,attempt_eq]
            cases attempt .grow (some (.shared old (some cap))) (.number (.ofNat n)) with
            | none => rfl
            | some _ => exact Query.read _

theorem no_call {old cap size : Nat} {v : Growth} :
    Seen (dispatch strict "ab" old cap size) v ↔ v = ⟨.missing,0,old⟩ := by
  rw [Seen,Query.trace,dispatch_eq,no_invocation]
  exact ⟨fun h => (Option.some.inj h).symm,fun h => congrArg some h.symm⟩

theorem real_call {old cap size : Nat} {v : Growth}
    (ok : Seen (dispatch strict "sab" old cap size) v) : v.calls = 1 := by
  rw [Seen,Query.trace,dispatch_eq] at ok
  exact called_once ok

def checkResult (s : Bool) : Code Unit Unit :=
  (reference s "result").bind fun
    | (.normal (.object 0 false,.primitive .undef),_) => .done ()
    | _ => .blocked "expected unassigned result"

theorem checkedResult (s : Bool) : Seen (checkResult s) () := by
  rw [checkResult,composed]
  refine ⟨(.normal (.object 0 false,.undef),environment),?_,done.mpr rfl⟩
  rw [Seen,Query.trace,reference_eq];exact (declared s).2.2

end JsProof.Test262.BufferBoundaryComposition
