import FlowPromiseTailRegister
import FlowLinearObserve

/-! Synchronous setup evaluates species separately for finally and for
the inner then. Sibling reactions subscribe to the same parent in order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseTailComposition
open PromiseTail
open Objects (ObjectId Key)
open PromiseMethod (Pair Job)
open Async (Outcome)
open AsyncPromiseFinally (Constructor Cause)
open Flow.Linear
open Flow.Linear.Query (eval)

def testInstance (id : Nat) (c : InstanceCheck) (s : State) :=
  (s.core.constructorOf id >>= fun family => instanceOf family c.derived) == some c.expected

theorem tests_eq (id : Nat) (xs : List InstanceCheck) (s : State) :
    (xs.map (testInstance id)).all (· s) = asserted s id xs := by
  induction xs with
  | nil => rfl
  | cons c xs ih => rw [List.map_cons,List.all_cons,ih,asserted]; rfl

def startWith (source : Nat) : File → Task Unit
  | .cleanup _ _ tests =>
    (choose source).bind fun c => .read fun t => .write {t with saved := some c} <|
      (subscribe source (.inherit .cleanup)).bind fun cap =>
        observe (tests.map (testInstance cap.dest)) (.done ())
  | .siblings .. =>
    (subscribe source (.sibling false)).bind fun _ =>
      (subscribe source (.sibling true)).bind fun _ => .done ()

theorem start_eq (id : Nat) (f : File) (s : State) :
    store (startWith id f) s = start s id f := by
  cases f with
  | cleanup _ _ xs =>
    rw [startWith,store_bind,choose_eq,start]
    rcases lookupSpecies s id with _|⟨c,t⟩
    · rfl
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_read,store_write,store_bind,subscribe_eq]
    rcases register {t with saved := some c} id (.inherit .cleanup) with _|⟨cap,u⟩
    · rfl
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store,observe_eq,tests_eq]
    cases asserted u cap.dest xs <;> rfl
  | siblings =>
    rw [startWith,store_bind,subscribe_eq,start]
    rcases register s id (.sibling false) with _|⟨_,t⟩
    · rfl
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_bind,subscribe_eq]
    cases register t id (.sibling true) <;> rfl

def launch (f : File) : Task Unit :=
  (ready .native f.cause (Async.outcome f.initial Async.undef)).bind fun id => startWith id f

theorem launch_eq (f : File) : store (launch f) {} = f.launch := by
  rw [launch,store_bind,ready_eq,File.launch]
  change ((AsyncPromiseFinally.immediate {} .native f.cause (Async.outcome f.initial Async.undef)).map _
    >>= _) = _
  rcases AsyncPromiseFinally.immediate {} .native f.cause (Async.outcome f.initial Async.undef) with
    _|⟨id,t⟩
  · rfl
  · exact start_eq id f {core := t}

end JsProof.Test262.PromiseTailComposition
