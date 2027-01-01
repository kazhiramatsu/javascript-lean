import FlowPromiseIdentitySelect
import Test262PromiseIdentityDeferred

/-! The captured then method is an independent job. It inspects both
pending slots and invokes the saved function before the second
constructor access. TypeError rejects the destination with a fresh
object. A valid species subscribes the original pending promise. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseIdentityComposition
open PromiseIdentity
open Objects (ObjectId Key)
open PromiseLift (Val Heap target native builtin thenKey ctorKey initialArg otherArg log)
open PromiseLiftComposition (access access_eq)
open Flow.Linear
open Flow.Linear.Query (eval)

def prepare (x : Owner) : Code Heap Started :=
  (assign ctorKey x.value).bind fun _ => start owner

theorem prepare_eq (x : Owner) :
    effect (prepare x) (initial true) = (launch x).map paired := by
  rw [prepare,Flow.Linear.resume,assign_eq,launch]
  cases replace (initial true) ctorKey x.value with
  | none => rfl
  | some t => exact start_eq owner t

def finish (t : End) := (t,t.heap)

def raise (dest : Nat) : Code Heap End :=
  .read fun h =>
    let (id,t) := h.allocate {}
    .write t <| .read fun u =>
      fetch (u.extra.ledger.settle dest (.rejected (.object id))) fun m =>
        .write (update u m) (.read fun final => .done ⟨final,some id⟩)

theorem raise_eq (dest : Nat) (h : Heap) :
    effect (raise dest) h = (PromiseIdentity.reject h dest).map finish := by
  rw [raise,effect,effect,effect,Flow.Linear.lookup,PromiseIdentity.reject]
  generalize h.allocate {} = pair
  obtain ⟨id,t⟩ := pair
  dsimp only
  cases t.extra.ledger.settle dest (.rejected (.object id)) <;> rfl

def subscribe : Code Heap End :=
  .read fun h => allocateOne.bind fun _ =>
    insist (h.extra.ledger.fresh == link.result) <| .read fun u =>
      fetch (u.extra.ledger.subscribe 0 link) fun m =>
        .write (update u m) (.read fun final => .done ⟨final,none⟩)

theorem subscribe_eq (h : Heap) :
    effect subscribe h = (forward h).map finish := by
  rw [subscribe,effect,sequence,allocate_eq,forward]
  generalize allocate h = pair
  obtain ⟨_,t⟩ := pair
  dsimp only [Option.bind_eq_bind,Option.bind]
  cases (h.extra.ledger.fresh == link.result) with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,effect,Flow.Linear.lookup]
    cases t.extra.ledger.subscribe 0 link <;> rfl

def route (j : Job) : Objects.Completion Val → Code Heap End
  | .typeError => raise j.destination
  | .normal (.object id) => insist (id == native) subscribe
  | _ => .blocked "unexpected species"

def issue (j : Job) : Code Heap End :=
  .read fun h => .write (invoke h j) <|
    (PromiseLiftComposition.lookup j.source (.object j.source)).bind (route j)

def pending (h : Heap) (id : Nat) : Bool :=
  match h.extra.ledger.lookup id with
  | some (.pending []) => true
  | _ => false

theorem pending_cases {A : Type} (h : Heap) (id : Nat) (k : Option A) :
    ((guard (pending h id) : Option Unit) >>= fun _ => k) = (do
      let some (.pending []) := h.extra.ledger.lookup id | none
      k) := by
  rw [pending]
  rcases h.extra.ledger.lookup id with _|⟨_|_⟩|_
  all_goals rfl

def perform (j : Job) : Code Heap End :=
  insist (j.source == target && j.destination == 1 && j.method == builtin) <|
    .read fun h => insist (pending h 0) (insist (pending h j.destination) (issue j))

theorem perform_eq (j : Job) (h : Heap) :
    effect (perform j) h = (deliver h j).map finish := by
  rw [perform,deliver]
  cases (j.source == target && j.destination == 1 && j.method == builtin) with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,effect,Flow.Linear.test,pending_cases,
      show (guard (true = true) : Option Unit) = some () by rfl]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rcases h.extra.ledger.lookup 0 with _|⟨_|_⟩|_
    · rfl
    · dsimp only
      rw [Flow.Linear.test,pending_cases]
      rcases h.extra.ledger.lookup j.destination with _|⟨_|_⟩|_
      · rfl
      · dsimp only
        rw [issue,effect,effect,sequence,PromiseLiftComposition.lookup_eq]
        rcases PromiseLift.species (invoke h j) j.source (.object j.source) with _|⟨r,t⟩
        · rfl
        cases r with
        | typeError => exact raise_eq _ _
        | normal v =>
          cases v with
          | object id =>
            dsimp only [Option.bind_eq_bind,Option.bind,route]
            cases (id == native) with
            | false => rfl
            | true => exact subscribe_eq t
          | _ => rfl
        | _ => rfl
      all_goals rfl
    all_goals rfl

def drainOne (s : Started) : Code Heap End :=
  match s.next with
  | none => .read fun h => .done ⟨h,none⟩
  | some j => perform j

theorem drain_eq (s : Started) :
    effect (drainOne s) s.heap = (drain s).map finish := by
  rw [drainOne,drain]
  cases s.next with
  | none => rfl
  | some => exact perform_eq ..

end JsProof.Test262.PromiseIdentityComposition
