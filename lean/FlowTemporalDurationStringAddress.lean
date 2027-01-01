import FlowTemporalDurationGraphConversion

/-!
The source environment stores values and forgets object identity. Keep the
actual address for each declaration. Only when starting in an arbitrary
older environment with no usable address do we search the finite heap.
This search cannot fabricate a slot beyond the set of allocated nodes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationStringComposition
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (key V)
open TemporalInvalid (Realm Site)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open TemporalShiftSeriesComposition (make make_iff stored stored_iff verify verify_iff Frame
  combine stationary allocation_frame)
variable {S : Type} {sys : Machine S} {r : Realm} {s : Site} {w t u z h : World S}
  {f : Family} {i j a b : ObjectId} {x y : Payload} {d : Duration} {value : V}
  {strict helper sub first : Bool} {text : Text} {n : Int} {name : String}
open TemporalDurationString (Argument Call Query Statement Make Stored Ambient Expect Observed
  Converted Invocation Epoch Left Compared Env fresh reserve Answer Runs Locals)
variable {expected : Expect} {result : TemporalDurationString.Result} {e : Env}
  {p : TemporalDurationString.Program} {q : Query} {arg : Argument} {op : Call}
open TemporalShiftSeries (Locations put)
variable {loc : Locations} {flag : Bool} {items rest : List Statement}

def contains (r : Realm) (w : World S) (x : Payload) (i : ObjectId) : Bool :=
  x.valid && decide (w.internal i = some x ∧
    w.heap.node i = some {prototype := some (r.prototype x.family)})

theorem contains_iff : contains r w x i = true ↔ Stored r w i x := by
  rw [contains,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨v,a,b⟩ => ⟨v,a,b⟩,fun hit => ⟨hit.valid,hit.slot,hit.node⟩⟩

def scan (ok : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n+1 => if ok n then some n else scan ok n

theorem scanned {ok : Nat → Bool} {n : Nat} (hit : scan ok n = some i) : ok i = true := by
  induction n with
  | zero => cases hit
  | succ n ih =>
    rw [scan] at hit
    split at hit
    · cases hit; assumption
    · exact ih hit

theorem searchable {ok : Nat → Bool} {n : Nat} (yes : ok i = true) (lt : i < n) :
    ∃ j, scan ok n = some j := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    rw [scan]
    by_cases no : ok n = true
    · rw [ite_eq_left no]
      exact ⟨_,rfl⟩
    · rw [ite_eq_right no]
      refine ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) ?_)
      intro eq
      exact no (eq ▸ yes)

def locate (r : Realm) (w : World S) (x : Payload) (preferred : ObjectId) : Option ObjectId :=
  if contains r w x preferred then some preferred else scan (contains r w x) w.heap.nodes.length

theorem located (hit : locate r w x a = some i) : Stored r w i x := by
  rw [locate] at hit
  split at hit
  · cases hit; exact contains_iff.mp (by assumption)
  · exact contains_iff.mp (scanned hit)

theorem preferred (held : Stored r w i x) : locate r w x i = some i := by
  rw [locate,ite_eq_left (contains_iff.mpr held)]

theorem available (held : Stored r w i x) (a : ObjectId) :
    ∃ j, locate r w x a = some j := by
  rw [locate]
  by_cases pass : contains r w x a = true
  · rw [ite_eq_left pass]
    exact ⟨_,rfl⟩
  · rw [ite_eq_right pass]
    exact searchable (contains_iff.mpr held) (Heap.node_lt held.node)

def Exact (r : Realm) (w : World S) (e : Env) (loc : Locations) :=
  ∀ n x, TemporalDurationString.lookup e n = some x → Stored r w (loc n) x

theorem preferred_name (exactAt : Exact r w e loc)
    (key : TemporalDurationString.lookup e name = some x) :
    locate r w x (loc name) = some (loc name) := preferred (exactAt _ _ key)

end JsProof.Test262.TemporalDurationStringComposition
