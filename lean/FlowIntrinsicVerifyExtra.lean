import FlowIntrinsicVerifyRead

/-!
An attempted call or construction re-evaluates the whole reference.
The TypeError assertion succeeds precisely when the capability gate
rejects before entry, independent of the behavior of a potential dispatch.
Separate assertions about a name or a type likewise have separate reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicVerifyComposition
open Objects IntrinsicVerify IntrinsicPlans
open IntrinsicOwn (Reads HasSlot)
open GeneratorMeta (V key)
open Flow (Runs)
variable {S : Type} {r : Layout S} {p : IntrinsicVerify.Program} {s : Site}
  {h t u : Heap S} {i : ObjectId} {k : Key} {v x : V}
  {target : Target} {call : Calls S}

def reject (r : Layout S) (mode : Mode) : Code S Unit :=
  match r.value with
  | .object i => ensure (decide (allowed r.caps mode i = false))
  | _ => .blocked "expected a namespace object"

theorem denied {mode : Mode} (eq : r.value = .object i) :
    Rejected r mode ↔ allowed r.caps mode i = false := by
  constructor
  · rintro ⟨j,val,always⟩
    cases (eq.symm.trans val)
    have test := always (fun h => (.normal r.value,h))
    cases gate : allowed r.caps mode i with
    | false => rfl
    | true => rw [enter,gate] at test; cases test
  · intro no
    exact ⟨_,eq,fun dispatch => by rw [enter,no]; rfl⟩

theorem reject_checked (r : Layout S) (mode : Mode) :
    Checks r.heap (reject r mode) (Rejected r mode) := by
  unfold reject
  cases val : r.value with
  | object i => exact Checks.congr (Checks.test _) (denied val).symm
  | primitive | symbol =>
    intro t
    constructor
    · intro bad; cases bad
    · rintro ⟨⟨_,eq,_⟩,_⟩; cases val.symm.trans eq

def assertion (r : Layout S) (target : Target) (expected : V) : Code S Unit :=
  seq (reference r target)
    (ensure (decide (IntrinsicType.typeOf r.caps.callable r.value = expected)))

theorem assertion_checked (r : Layout S) (target : Target) (x : V) :
    Checks r.heap (assertion r target x)
      (r.Read target ∧ IntrinsicType.typeOf r.caps.callable r.value = x) :=
  Checks.both (reference_checked r target) (Checks.test _)

def additional (r : Layout S) (target : Target) : Extra → Code S Unit
  | .none => .done ()
  | .repeatType expected => assertion r target expected
  | .readName expected =>
    seq (reference r target) (seq (ensure (decide (r.value = .object r.holder)))
      (equal r.holder (key "name") expected))
  | .attempts =>
    seq (seq (reference r target) (reject r .invoke))
      (seq (reference r target) (reject r .construct))

theorem additional_checked (r : Layout S) (target : Target) (extra : Extra) :
    Checks r.heap (additional r target extra) (extra.Observes r target) := by
  cases extra with
  | none => exact Checks.yes
  | repeatType v => exact assertion_checked r target v
  | readName v =>
    exact Checks.both (reference_checked r target)
      (Checks.both (Checks.test (r.value = .object r.holder)) (Checks.get _ _ _))
  | attempts =>
    exact Checks.both (Checks.both (reference_checked r target) (reject_checked r .invoke))
      (Checks.both (reference_checked r target) (reject_checked r .construct))

end JsProof.Test262.IntrinsicVerifyComposition
