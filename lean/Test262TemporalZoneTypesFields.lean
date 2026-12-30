import Test262TemporalZoneTypesRealm

/-!
Preserve the category and identity of any ECMAScript value stored in
one field. Reads of all earlier fields still see the corresponding
literal descriptor or an absent property.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Fault errors Part)
open TemporalCalendar (Sample Row Cell)
open TemporalZoneWrong (Bad failure checkRows)
open TemporalRound (Point Held Created)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
open GeneratorMeta (V key ascii)
variable {S : Type} {w u t z : World S} {i j k fn : ObjectId} {r : Realm}
  {te : TypeErrorInfo} {p : Program} {b : Entry} {d strict : Bool} {v : V}

open TemporalTypes (Bag Atom Seen Access build)

def extra (r : Realm) (xs : Bag) (k : Part) (v : V) :=
  (build r xs).put k.key (.data v true true true)

variable {xs : Bag} {field : Part} {ks : List Part}

structure Plain (r : Realm) (xs : Bag) (field : Part) (v : V)
    (w : World S) (i : ObjectId) : Prop where
  node : w.heap.node i = some (extra r xs field v)
  noSlot : w.internal i = none

theorem Plain.keep (h : Plain r xs field v w i) (e : w.extendsHeap t) :
    Plain r xs field v t i := ⟨(e.2 _ _ h.node).1,(e.2 _ _ h.node).2.trans h.noSlot⟩

theorem Plain.other (h : Plain r xs field v w i) (clean : TemporalTypes.Clean r w)
    (a : Part) (diff : a ≠ field) : Seen w i a (TemporalTypes.lookup a xs) := by
  intro call
  have own : (extra r xs field v).own a.key = (TemporalTypes.lookup a xs).map Atom.data := by
    rw [extra,Object.own_put_other _ (TemporalTypes.apart diff),TemporalTypes.owns]
  cases hit : TemporalTypes.lookup a xs with
  | some v =>
    rw [hit] at own
    exact ⟨_,Search.own h.node own,Objects.Read.data⟩
  | none =>
    rw [hit] at own
    obtain ⟨o,base,last,missing⟩ := clean
    exact ⟨_,Search.parent h.node own (TemporalTypes.parent r xs)
      (Search.missing base (missing a) last),Objects.Read.absent⟩

theorem Plain.before (h : Plain r xs field v w i) (clean : TemporalTypes.Clean r w)
    (apart : field ∉ ks) (ok : TemporalTypes.scan xs ks = some .proceed) :
    Access w i xs ks .proceed := by
  induction ks with
  | nil => exact .done
  | cons a as ih =>
    rw [TemporalTypes.scan] at ok
    cases hit : TemporalTypes.convert a (TemporalTypes.lookup a xs) with
    | none => rw [hit] at ok;cases ok
    | some out =>
      rw [hit] at ok
      cases out with
      | range => cases ok
      | proceed =>
        exact .more (h.other clean _ (fun eq => apart (eq ▸ .head _)))
          (TemporalTypes.converted hit) (ih (fun mem => apart (.tail _ mem)) ok)

def fields (year2020 : Bool) : Bag :=
  [(.day,.int 2),(.month,.int 5),(.year,.int (if year2020 then 2020 else 2000))]

structure ReadZone (w : World S) (i : ObjectId) (year2020 : Bool) (v : V) : Prop where
  noSlot : w.internal i = none
  earlier : Access w i (fields year2020) TemporalZoneBag.beforeZone .proceed
  final : ∀ call, Get call w.heap i Part.timeZone.key (.object i) 2 (.normal v,w.heap)
  skipsYear : Part.year ∉ TemporalZoneBag.beforeZone ++ [Part.timeZone]

theorem readZone {year2020 : Bool} (h : Plain r (fields year2020) .timeZone v w i)
    (clean : TemporalTypes.Clean r w) : ReadZone w i year2020 v :=
  ⟨h.noSlot,h.before clean (by decide) (by cases year2020 <;> rfl),
   fun _ => ⟨_,Search.own h.node (Object.own_put _ _ _),Objects.Read.data⟩,by decide⟩

end JsProof.Test262.TemporalZoneTypes
