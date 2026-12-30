import ObjectArrayDenseLookup
import Test262IntlSegmentIndexConversion
import ObjectArrayDenseTrace

/-!
A predicate on the actual indices after array element evaluation.
Track ToNumber and index truncation separately. A negative fraction
between -1 and 0 truncates to zero and is not accepted for nonempty text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentIndex
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntlSegments (storage current createdHere)
open Intl.Segments (Boundary containing within outside invalid)
open ArraySearch (truncate)
open ArrayCallback.Dense (ops buffer request events executes)
open IntlConstruction (calls)

def objectOK : V → Bool
  | .object i => decide (i = 18 ∨ i = 19 ∨ i = 20)
  | _ => true

theorem admitted {x : V} (ok : objectOK x = true) : Admitted x := by
  cases x with
  | object => rw [Admitted];exact of_decide_eq_true ok
  | _ => trivial

def expected (m : Mode) (n : Nat) : Objects.Completion Number → Bool
  | .typeError => decide (m = .throws)
  | .normal x => decide (m = .outside) && (within n (truncate x)).isNone
  | .throwValue _ => false

def check (m : Mode) (n : Nat) (x : V) :=
  objectOK x && match convert n initial x with
  | some (r,_) => expected m n r
  | none => false

def Converted (n : Nat) (x : V) (r : Objects.Completion Number) :=
  Strings.Coerced (IntlSegmentIndex.ops n) initial x .number codec.asNumber (r,initial)

def Observed (m : Mode) (s : Text) (x : V) : Prop :=
  match m with
  | .throws => Converted s.length x .typeError ∧
    ∀ locate : Boundary Unit, containing (storage s) current x initial (convert s.length) locate =
      some (.typeError,initial)
  | .outside => ∃ y, Converted s.length x (.normal y) ∧
    within s.length (truncate y) = none ∧
    ∀ locate : Boundary Unit, containing (storage s) current x initial (convert s.length) locate =
      some (.normal Objects.Value.undef,initial)

theorem observed {m s x} (ok : check m (List.length s) x = true) : Observed m s x := by
  rw [check,Bool.and_eq_true] at ok
  obtain ⟨allowed,ok⟩ := ok
  cases ran : convert s.length initial x with
  | none => rw [ran] at ok; cases ok
  | some out =>
    obtain ⟨r,t⟩ := out
    have eq := preserves (admitted allowed) ran
    subst t
    rw [ran] at ok
    have converted : Converted s.length x r := Strings.coerce_iff.mp ran
    cases r with
    | throwValue => cases ok
    | typeError =>
      have mEq : m = .throws := of_decide_eq_true ok
      subst m
      exact ⟨converted,invalid (createdHere s).data ran⟩
    | normal y =>
      change (decide (m = .outside) && (within s.length (truncate y)).isNone) = true at ok
      rw [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨rfl,miss⟩ := ok
      have absent : within s.length (truncate y) = none := by
        cases h : within s.length (truncate y) with
        | none => rfl
        | some => rw [h] at miss;cases miss
      exact ⟨y,converted,absent,outside (createdHere s).data ran absent⟩

namespace Visit
open ArrayCallback.Dense

def arrayParent := (buffer (some 0) []).put (key "forEach")
  (.data (.object 25) true false true)
def state :=
  let h := (initial.allocate arrayParent).2
  let h := (h.allocate (GeneratorMeta.fn 1 "forEach" 1)).2
  (h.allocate (GeneratorMeta.fn 1 "" 1)).2
def realm (xs : List V) := (state.allocate (buffer (some 24) xs)).2

def Holds (xs : List V) (p : V → Bool) : Prop :=
  Get calls (realm xs) 27 (key "forEach") (.object 27) 2 (.normal (.object 25),realm xs) ∧
  ArrayCallback.Executes (ArrayCallback.Dense.ops calls 26 p) (realm xs) (request 27 26)
    ⟨.normal .undef,realm xs,events 27 26 0 xs⟩ ∧
  (events 27 26 0 xs).length = xs.length

theorem traversal {xs : List V} {p : V → Bool}
    (size : xs.length ≤ Arrays.maxLength) (ok : xs.all p = true) : Holds xs p :=
  by
    have node : (realm xs).node 27 = some (buffer (some 24) xs) := state.node_allocate _
    have parent : (realm xs).node 24 = some arrayParent :=
      Heap.allocate_preserves (h:=state) (by kernel_rfl) _
    exact ⟨inherited calls rfl (by decide) size node parent (Object.own_put ..),
      executes calls _ node size ok,count ..⟩
end Visit

end JsProof.Test262.IntlSegmentIndex
