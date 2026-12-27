import Test262TypedArrayDeleteTrace

/-! A completed visit must restore the shared prototype, preserve the
detach state, and show that no trap was invoked. A list of keys uses
the existing dense forEach semantics and fresh local representatives. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayDelete
open Objects
open TypedArrayOrdinary (Store)
open TypedArrayIndex (Prepared Snapshot)
open Values (Text Datum)

def once (p : Program) (h : Store) (strict : Bool) (arg : Text) :=
  match run p.sample strict arg h p.body with
  | none => false
  | some t => decide (t.node 2 = h.node 2 ∧ t.extra.detached = p.detach ∧ t.extra.trace = [])

def Visit (p : Program) (a : Snapshot) (h : Store) (strict : Bool) (arg : Text) :=
  ∃ t, History a strict arg h p.body t ∧ t.node 2 = h.node 2 ∧
    t.extra.detached = p.detach ∧ t.extra.trace = []

variable {p : Program} {k : TypedArrays.Element} {f : TypedArrayFamily.Factory} {little : Bool}
  {mem : DataViews.Bytes} {strict : Bool} {arg : Text} {h : Store}

theorem visit_iff (ready : Prepared p.sample k f little mem) :
    once p h strict arg = true ↔ Visit p (p.sample.snapshot k f little mem) h strict arg := by
  rw [once]
  constructor
  · intro ok
    cases result : run p.sample strict arg h p.body with
    | none => rw [result] at ok;cases ok
    | some t =>
      rw [result] at ok
      exact ⟨t,(history_iff ready).mp result,of_decide_eq_true ok⟩
  · rintro ⟨t,trace,rest⟩
    rw [(history_iff ready).mpr trace]
    exact decide_eq_true rest

def invoke (p : Program) (h : Store) (strict : Bool) : DenseForEach.Body Unit :=
  fun _ item _ => match item with
    | .text arg => if once p h strict arg then some () else none
    | _ => none

theorem traversal (keys : List Text) (ok : ∀ x ∈ keys, once p h strict x = true)
    (i : Nat) :
    DenseForEach.Traversed (invoke p h strict) i (keys.map Datum.text) () () := by
  induction keys generalizing i with
  | nil => exact .nil
  | cons k rest ih =>
    refine .cons ?_ (ih (fun x hit => ok _ (.tail _ hit)) _)
    change (if once p h strict k then some () else none) = _
    rw [ite_eq_left (ok _ (.head _))]

def Dense (p : Program) (h : Store) (strict : Bool) (keys : List Text) : Prop :=
  let xs := keys.map Datum.text
  ArrayCallback.Executes (DenseForEach.ops (invoke p h strict))
    (DenseForEach.heap 0 xs () true) DenseForEach.request
    ⟨.normal .undef,DenseForEach.heap xs.length [] (),DenseForEach.events 0 xs⟩

inductive Swept (p : Program) (a : Snapshot) (h : Store) (strict : Bool) : Option (List Text) → Prop where
  | one : Visit p a h strict [] → Swept p a h strict none
  | loop : keys.length ≤ ArraySearch.limit → (∀ x ∈ keys, Visit p a h strict x) →
      Dense p h strict keys → Swept p a h strict (some keys)

def batch (p : Program) (h : Store) (strict : Bool) : Option (List Text) → Bool
  | none => once p h strict []
  | some keys => decide (keys.length ≤ ArraySearch.limit) && keys.all (once p h strict)

theorem swept_iff (ready : Prepared p.sample k f little mem) :
    batch p h strict args = true ↔ Swept p (p.sample.snapshot k f little mem) h strict args := by
  cases args with
  | none =>
    constructor
    · intro ok;exact .one ((visit_iff ready).mp ok)
    · intro result;cases result with | one visit => exact (visit_iff ready).mpr visit
  | some keys =>
    rw [batch,Bool.and_eq_true,decide_eq_true_iff,Values.checked_all]
    constructor
    · rintro ⟨size,done⟩
      have bound : (keys.map Datum.text).length ≤ ArraySearch.limit := by
        rw [List.length_map];exact size
      exact .loop size (fun x member => (visit_iff ready).mp (done x member))
        ((traversal keys done 0).executed bound)
    · intro result
      cases result with
      | loop size visits _ =>
        exact ⟨size,fun x member => (visit_iff ready).mpr (visits x member)⟩

end JsProof.Test262.TypedArrayDelete
