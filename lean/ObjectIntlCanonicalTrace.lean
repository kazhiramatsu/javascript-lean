import ObjectIntlCanonicalWalk

/-!
Relate the executable traversal to an ordered trace of lookups,
normalization and abrupt exits. In particular neither the getter
nor any later index can be consulted following an abrupt has trap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Canonical
open Values (Text)
open Outcome (after_iff Follows)
open ArraySearch (toLength truncate)
variable {S : Type}

inductive Recorded (ops : Ops S) (seen : Tags) (tag : Text) (h : Heap S) : Outcome S Tags → Prop where
  | invalid : Locales.malformed tag = true → Locales.Invalid tag →
      Recorded ops seen tag h (range ops h)
  | addTag : canonical tag = some c → Admitted tag c →
      Recorded ops seen tag h (.normal (add seen c),h)

variable {ops : Ops S} {h : Heap S} {seen : Tags} {tag : Text} {out : Outcome S Tags}

theorem Admitted.ok {name} (a : Admitted tag name) : Locales.malformed tag = false := by
  cases bad : Locales.malformed tag with
  | false => rfl
  | true => exact False.elim ((Locales.invalid bad).impossible a.enclosed)

theorem record_iff :
    record ops seen tag h = some out ↔ Recorded ops seen tag h out := by
  constructor
  · intro ok
    rw [record] at ok
    split at ok
    · next bad => cases ok; exact .invalid bad (Locales.invalid bad)
    · cases proposed : canonical tag with
      | none => rw [proposed] at ok; cases ok
      | some name =>
        rw [proposed] at ok; cases ok
        exact .addTag proposed (accepted proposed)
  · intro proof
    cases proof with
    | invalid bad _ => rw [record,bad]; rfl
    | addTag exactName permitted => rw [record,permitted.ok]; rw [exactName]; rfl

def Gets (ops : Ops S) (i k : Nat) (seen : Tags) (h : Heap S) : Outcome S Tags → Prop :=
  Follows (fun x => ops.indexed.get h i (Assign.indexKey k) = some x) fun v t =>
    Follows (fun x => render ops t v = some x) (Recorded ops seen)

def Checks (ops : Ops S) (i k : Nat) (seen : Tags) (h : Heap S) : Outcome S Tags → Prop :=
  Follows (fun x => ops.indexed.has h i (Assign.indexKey k) = some x) fun present t =>
    if present then Gets ops i k seen t else fun result => (.normal seen,t) = result

variable {i k count : Nat}

theorem read_iff : read ops h i k seen = some out ↔ Gets ops i k seen h out :=
  after_iff (fun _ => Iff.rfl) fun _ _ =>
    after_iff (fun _ => Iff.rfl) (fun _ _ => record_iff)

theorem item_iff : item ops h i k seen = some out ↔ Checks ops i k seen h out := by
  apply after_iff (fun _ => Iff.rfl)
  intro present t
  cases present with
  | true => exact read_iff
  | false => exact ⟨Option.some.inj,congrArg some⟩

def Visited (ops : Ops S) (i : Nat) :
    Nat → Nat → Tags → Heap S → Outcome S Tags → Prop
  | 0,_,seen,h => fun result => (.normal seen,h) = result
  | n+1,k,seen,h => Follows (Checks ops i k seen h) (Visited ops i n (k+1))

theorem walked : walk ops i count k seen h = some out ↔ Visited ops i count k seen h out := by
  induction count generalizing k seen h with
  | zero => exact ⟨Option.some.inj,congrArg some⟩
  | succ n ih =>
    rw [walk,Visited]
    exact after_iff (fun _ => item_iff) fun _ _ => ih

def Traversed (ops : Ops S) (i : Nat) (h : Heap S) : Outcome S Tags → Prop :=
  Follows (fun x => ops.indexed.get h i Assign.lengthKey = some x) fun v t =>
    Follows (Strings.Coerced ops.strings t v .number ops.strings.codec.asNumber) fun n u =>
      Visited ops i (toLength (truncate n)) 0 [] u

theorem scan_iff : scan ops i h = some out ↔ Traversed ops i h out :=
  after_iff (fun _ => Iff.rfl) fun _ _ =>
    after_iff (fun _ => Strings.coerce_iff) (fun _ _ => walked)

end JsProof.Objects.Intl.Canonical
