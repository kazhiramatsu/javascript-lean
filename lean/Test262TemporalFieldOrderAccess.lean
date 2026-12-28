import ObjectTemporalFieldOrderMonth
import ObjectTemporalFieldOrderSettings
import Test262TemporalObserved
import Test262TemporalTypesRead

/-!
Automatic conversions are performed after each property read. Use
the full MonthCode grammar for this step. The ISO constraint on a
syntactically well-formed code belongs to calendar resolution later.
The input record is an ordinary object with an unmodified parent.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldOrder
open Objects Objects.Temporal
open Objects.Temporal.Observed
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

open TemporalTypes (Part Atom Stored Clean Seen)
open Objects.Temporal.FieldOrder
open TemporalObserved (unfoldReads results critical_get)

def prepares (k : Part) (value : Option Atom) : Bool :=
  match k,value with
  | .monthCode,some (.text s) => (parseCode s).isSome
  | k,v => decide (TemporalTypes.convert k v = some .proceed)

inductive Prepared (k : Part) : Option Atom → Prop where
  | common {v} : TemporalTypes.Result k v .proceed → Prepared k v
  | parsed {s c} : k = .monthCode → parseCode s = some c → Prepared k (some (.text s))

theorem prepared {k : Part} {a : Option Atom} (h : prepares k a = true) : Prepared k a := by
  unfold prepares at h
  split at h
  · rename_i s
    cases eq : parseCode s with
    | none => rw [eq] at h; cases h
    | some c => exact .parsed rfl eq
  · exact .common (TemporalTypes.converted (of_decide_eq_true h))

def scan (xs : TemporalTypes.Bag) (keys : List Part) : Bool :=
  keys.all fun k => prepares k (TemporalTypes.lookup k xs)

inductive Access (w : World S) (i : ObjectId) (xs : TemporalTypes.Bag) : List Part → Prop where
  | nil : Access w i xs []
  | more {k ks} : Seen w i k (TemporalTypes.lookup k xs) → Prepared k (TemporalTypes.lookup k xs) →
      Access w i xs ks → Access w i xs (k::ks)

theorem reads {S : Type} {w : World S} {i : ObjectId} {r : Realm} {keys : List Part}
    {xs : TemporalTypes.Bag} (held : Stored r xs i w) (clean : Clean r w)
    (ok : scan xs keys = true) : Access w i xs keys := by
  unfold scan at ok
  induction keys with
  | nil => exact .nil
  | cons k ks ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .more (held.read clean k) (prepared ok.1) (ih ok.2)

theorem project {b : Bag} {keys : List Field} {events : List Event}
    (proof : Validated b keys events) (start : List Event) :
    unfoldReads b keys start = some (results b keys,start ++ events) := by
  induction proof generalizing start with
  | nil => simp [results,unfoldReads]
  | more found ok _ _ _ ih =>
    rw [unfoldReads,critical_get start found ok]
    dsimp only [Bind.bind,Option.bind]
    rw [ih]
    simp [results,found]

end JsProof.Test262.TemporalFieldOrder
