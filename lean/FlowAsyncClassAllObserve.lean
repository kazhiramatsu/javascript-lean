import FlowAsyncClassAllCommit

/-! A failed comparison rejects the observer promise. In a nested
    chain its local host callback throws, leaving a distinct unhandled
    rejection even when the outer chain has reported success. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncClassAllComposition
open Values Classes
open Classes.PrivateGenerator (Table)
open AsyncClassAll (Flavor Argument Work Batch Ledger Machine)
open Flow (Runs)

open AsyncClassAll (Slots matchesAll undef)
variable {b : Batch}

def scanSlots : Slots → List Datum → BCode Bool
  | [],[] => .done true
  | some x :: xs,y :: ys =>
    if Harness.same x y then scanSlots xs ys else .done false
  | _,_ => .done false

theorem matches_exact (xs : Slots) (ys : List Datum) {ok : Bool} {t : Batch} :
    Runs batchVM (scanSlots xs ys) b ok t ↔ matchesAll xs ys = ok ∧ b = t := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact Runs.done_iff
    | cons hd _ => cases hd <;> exact Runs.done_iff
  | cons y ys ih =>
    cases xs with
    | nil => exact Runs.done_iff
    | cons v xs =>
      cases v with
      | none => exact Runs.done_iff
      | some x =>
        rw [scanSlots,matchesAll]
        cases Harness.same x y
        · exact Runs.done_iff
        · exact ih xs

def compareSlot (ok : Bool) : BCode Unit :=
  record (fun p => p.settle 1 (if ok then undef else .rejected (.testError 0))) <|
    .read fun b => .write {b with checked := some ok} (.done ())

def compareAll (expected : List Datum) : BCode Unit :=
  .read fun b => check b.checked.isNone <|
    (scanSlots b.slots expected).bind compareSlot

theorem compare_exact (expected : List Datum) :
    Updates (compareAll expected) b (b.compare expected) := by
  rw [Batch.compare]
  apply Goes.read
  apply Goes.check
  have response : Updates (compareSlot (matchesAll b.slots expected)) b
      (do let ok := matchesAll b.slots expected
          let ledger ← b.ledger.settle 1 (if ok then undef else .rejected (.testError 0))
          return {b with ledger,checked := some ok}) := by
    apply Goes.record
    exact fun _ => Goes.read Goes.stop
  intro t
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨v,u,scan,tail⟩
    obtain ⟨rfl,rfl⟩ := (matches_exact _ _).mp scan
    exact response.mp tail
  · exact fun ok => ⟨_,_,(matches_exact _ _).mpr ⟨rfl,rfl⟩,response.mpr ok⟩

def notify (nested ok : Bool) : BCode Unit :=
  .read fun b => check b.reported.isNone <|
    record (fun p => p.settle 2 (if nested && !ok then .rejected (.testError 1) else undef)) <|
      .read fun after => .write {after with reported := some ok} (.done ())

theorem notify_exact (nested ok : Bool) :
    Updates (notify nested ok) b (b.notify nested ok) := by
  rw [Batch.notify]
  apply Goes.read
  apply Goes.check
  apply Goes.record
  exact fun _ => Goes.read Goes.stop

theorem detached_failure (openReport : b.reported = none)
    (unused : b.ledger.lookup 2 = some (.pending [])) :
    ∃ after, Runs batchVM (notify true false) b () after ∧ after.reported = some false ∧
      after.ledger.lookup 2 = some (.settled (.rejected (.testError 1))) ∧
      after.ledger.unhandled = 2 :: b.ledger.unhandled ∧
      ∀ outside, (Machine.complete ⟨after,outside⟩) = false := by
  obtain ⟨after,run,failure,response,missed⟩ := Batch.detached_failure openReport unused
  refine ⟨after,(notify_exact _ _).mpr run,failure,response,missed,?_⟩
  intro outside
  simp only [Machine.complete,failure,missed,List.isEmpty_cons,Bool.and_false,Bool.false_and]

end JsProof.Test262.AsyncClassAllComposition
