import Test262TemporalInlineOptionsParse

/-!
Resolve an ISO month by its number or an exact M01–M12 spelling.
The original argument object supplies every Get. Only the civil calculation
uses the derived numeric month. The time zone conversion admits UTC alone.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInlineOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live Fixture)
open TemporalTypes (Part Atom Stored Clean Bag)
open TemporalDefault (Expect Slot Amount)
open Constrain (Form)
open GeneratorMeta (ascii)
open TemporalTypes (scan admissible order validDuration duration)
open TemporalDefault (dateKeys patch initial)
open Constrain (finish Returned returned_iff)

variable {s : Subject} {a : Arguments} {o : Outcome} {b : Bag} {f : Family}
variable {p : Program} {z : Row} {x : Input} {v : Payload} {h : Bool}
variable {S : Type} {r : Realm} {w t u : World S} {i j n : ObjectId}

def spelled (xs : Bag) (m : Nat) :=
  match TemporalTypes.lookup .monthCode xs with
  | some (.text text) => decide (text = TemporalHelpers.monthCode m)
  | _ => false

def search (xs : Bag) : Nat → Option Nat
  | 0 => none
  | n + 1 => if spelled xs (n+1) then some (n+1) else search xs n

def codeMonth (xs : Bag) := search xs 12

def mapped (xs : Bag) := match codeMonth xs with
  | some m => (Part.month,Atom.int m)::xs
  | none => xs

def complete (f : Family) (xs : Bag) :=
  let has := fun k => (TemporalTypes.lookup k xs).isSome
  let byCode := codeMonth xs
  let month := (has .month && !has .monthCode) || (!has .month && byCode.isSome)
  let basic := has .year && month
  match f with
  | .date | .dateTime => basic && has .day
  | .time => !xs.isEmpty
  | .yearMonth => basic
  | .monthDay => byCode.isSome && !has .month && has .day
  | .zonedDateTime => basic && has .day && has .timeZone
  | _ => false

def factoryKeys (f : Family) :=
  dateKeys f ++ (if f = .time then [] else [.monthCode]) ++
    (if f = .zonedDateTime then [.timeZone] else [])

def factory (f : Family) (xs : Bag) : Option Payload :=
  if admissible (factoryKeys f) xs && complete f xs &&
      decide (scan xs (order false f) = some .proceed)
  then finish f (patch (mapped xs) initial)
  else none

structure Constructed (f : Family) (xs : Bag) (v : Payload) : Prop where
  keys : admissible (factoryKeys f) xs
  enough : complete f xs
  converted : scan xs (order false f) = some .proceed
  month : ∀ m, codeMonth xs = some m → 1 ≤ m ∧ m ≤ 12 ∧
    ∃ text, TemporalTypes.lookup .monthCode xs = some (.text text) ∧ text = TemporalHelpers.monthCode m
  output : Returned f (patch (mapped xs) initial) v

theorem searchHit {m limit : Nat} (ok : search b limit = some m) :
    1 ≤ m ∧ m ≤ limit ∧ spelled b m = true := by
  induction limit with
  | zero => cases ok
  | succ n ih =>
    rw [search] at ok
    split at ok
    · cases ok
      exact ⟨Nat.succ_le_succ (Nat.zero_le n),Nat.le_refl _,by assumption⟩
    · obtain ⟨lo,hi,name⟩ := ih ok
      exact ⟨lo,Nat.le.step hi,name⟩

theorem decoded {m : Nat} (ok : codeMonth b = some m) :
    1 ≤ m ∧ m ≤ 12 ∧ ∃ text, TemporalTypes.lookup .monthCode b = some (.text text) ∧
      text = TemporalHelpers.monthCode m := by
  obtain ⟨lo,hi,same⟩ := searchHit ok
  refine ⟨lo,hi,?_⟩
  unfold spelled at same
  split at same
  · exact ⟨_,by assumption,of_decide_eq_true same⟩
  · cases same

theorem constructed (ok : factory f b = some v) : Constructed f b v := by
  unfold factory at ok
  split at ok
  · rename_i yes
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
    exact ⟨yes.1.1,yes.1.2,yes.2,fun _ eq => decoded eq,returned_iff.mp ok⟩
  · cases ok

end JsProof.Test262.TemporalInlineOptions
