import ObjectTemporalPrecisionDelta
import Test262TemporalDelta
import Test262TemporalDurationRejectRealm

/-!
GetOptionsObject distinguishes an omitted argument from explicit
undefined at call entry. Both produce an empty null-prototype object.
An empty object literal and an arrow function keep distinct prototype
chains. A missing property and an own property storing undefined
produce the same value by different Get derivations.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrecision
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open GeneratorMeta (V key ascii)
open TemporalRound (Held Created)
open Precision (Fields Settings)

abbrev Entries := List (Field × V)

inductive Bag where
  | absent
  | missing
  | emptyFunction
  | literal (fields : Entries)
  deriving Repr, Lean.ToExpr

def prop (v : V) := Descriptor.data v true true true

/-- Fields are stored in reverse source order. -/
def build (r : Realm) : Entries → Object
  | [] => {prototype := some r.objectProto}
  | (k,v)::xs => (build r xs).put (fieldKey k) (prop v)

def field (k : Field) : Entries → Option V
  | [] => none
  | (j,v)::xs => if k = j then some v else field k xs

theorem own (r : Realm) (xs : Entries) (k : Field) :
    (build r xs).own (fieldKey k) = (field k xs).map prop := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨j,v⟩ := p
    rw [build,field]
    by_cases eq : k = j
    · subst j
      rw [ite_eq_left rfl,Object.own_put]
      rfl
    rw [ite_eq_right eq,Object.own_put_other _ (TemporalOptions.separate eq)]
    exact ih

theorem parent (r : Realm) (xs : Entries) :
    (build r xs).prototype = some r.objectProto := by
  induction xs with
  | nil => rfl
  | cons p xs ih => obtain ⟨_,_⟩ := p; exact ih

def Bag.object (r : Realm) (fn : ObjectId) : Bag → Object
  | .literal xs => build r xs
  | .emptyFunction => TemporalDurationReject.closure fn
  | .absent | .missing => {}

def Bag.lookup (b : Bag) (k : Field) : V :=
  match b with
  | .literal xs => (field k xs).getD .undef
  | _ => .undef

def Bag.supplied : Bag → Bool
  | .literal _ | .emptyFunction => true
  | _ => false

def Bag.arguments (j id : ObjectId) : Bag → List V
  | .absent => [.object j]
  | .missing => [.object j,.undef]
  | .emptyFunction | .literal _ => [.object j,.object id]

structure Pristine (r : Realm) (fn : ObjectId) (w : World S) : Prop where
  root : Clean r w
  function : ∃ o, w.heap.node fn = some o ∧ o.prototype = some r.objectProto ∧
    ∀ f, o.own (fieldKey f) = none

variable {S : Type} {r : Realm} {w t : World S} {fn i j : ObjectId} {b : Bag}

theorem Pristine.more (clean : Pristine r fn w) (ext : w.extendsHeap t) : Pristine r fn t := by
  obtain ⟨o,h,rest⟩ := clean.function
  exact ⟨clean.root.preserved ext,_,(ext.2 _ _ h).1,rest⟩

theorem witness (s : Site) :
    ∃ r fn, ∃ w : World Unit, Live r s w ∧ Pristine r fn w := by
  have g := TemporalDurationReject.Example.global s
  exact ⟨_,11,_,g.site,⟨{},rfl,rfl,fun _ => rfl⟩,
    ⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩⟩

def Seen (w : World S) (i : ObjectId) (b : Bag) (k : Field) : Prop :=
  ∀ calls, Get calls w.heap i (fieldKey k) (.object i) 3 (.normal (b.lookup k),w.heap)

theorem visible (clean : Pristine r fn w)
    (node : w.heap.node i = some (b.object r fn)) (k : Field) : Seen w i b k := by
  intro calls
  obtain ⟨o,last,stop,no⟩ := clean.root
  cases b with
  | absent | missing => exact ⟨_,Search.missing node rfl rfl,Objects.Read.absent⟩
  | emptyFunction =>
    obtain ⟨p,proto,link,clear⟩ := clean.function
    have first : (TemporalDurationReject.closure fn).own (fieldKey k) = none := by cases k <;> rfl
    exact ⟨_,Search.parent node first rfl
      (.parent proto (clear k) link (.missing last (no k) stop)),Objects.Read.absent⟩
  | literal xs =>
    have prop := own r xs k
    change Get _ _ _ _ _ _ (.normal ((field k xs).getD .undef),_)
    cases hit : field k xs with
    | some v =>
      rw [hit] at prop
      exact ⟨_,Search.own node prop,Objects.Read.data⟩
    | none =>
      rw [hit] at prop
      exact ⟨_,Search.parent node prop (parent _ _) (.missing last (no k) stop),Objects.Read.absent⟩

end JsProof.Test262.TemporalPrecision
