import Test262SmPromiseReactionJob
import Test262SmPromiseReactionEmpty

/-!
The three numeric inputs share one heap and one queue. The final race stays pending after its script and every possible next reaction step is absent in the closed profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmPromiseReaction
open Objects
open Values (Datum Text)
open GeneratorMeta (V World key num str flag fn hidden link functionProto objectProto)
open PromiseSurface (ctor proto speciesKey access prototypeObject)

namespace GetV

def h1 (n : Nat) := stop .all ready n
def h2 (n m : Nat) := stop .settled (h1 n) m
def s1 (n : Nat) := after .all ready n {}
def s2 (n m : Nat) := after .settled (h1 n) m (s1 n)
def s3 (n m k : Nat) := after .race (h2 n m) k (s2 n m)

structure Sequence (n m k : Nat) : Prop where
  first : Trip .all ready n {}
  second : Trip .settled (h1 n) m (s1 n)
  last : Trip .race (h2 n m) k (s2 n m)
  different : (items ready n).1 ≠ (items (h1 n) m).1
  firstKept : (s3 n m k).lookup 0 = some (.settled (payload ready n))
  secondKept : (s3 n m k).lookup 1 = some (.settled (payload (h1 n) m))
  stillPending : (s3 n m k).lookup 2 = some (.pending [])
  clean : (s3 n m k).unhandled = []
  idle : ∀ code, step (s3 n m k) code = none

theorem sequence (n m k : Nat) : Sequence n m k := by
  have w := initial_ready
  have u := w.next .all n
  have v := u.next .settled m
  refine ⟨trip w _ _ _,trip u _ _ _,trip v _ _ _,?_,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  have firstArray : (h1 n).node (items ready n).1 = some resultArray :=
    (settling w n {}).array
  have kept : (done (h1 n) m).2.node (items ready n).1 = some resultArray :=
    untouched (promised (h1 n)).2 m (Heap.allocate_preserves firstArray promiseObject)
  have fresh : (done (h1 n) m).2.node (items (h1 n) m).1 = none :=
    (done (h1 n) m).2.allocate_fresh resultArray
  intro eq
  rw [eq,fresh] at kept
  cases kept
end GetV

def Route.setup : Route → Prop
  | .custom => CustomProperties
  | .borrowed => ForeignProperties

-- A trailing variable declaration contributes empty. In the borrowed
-- case it preserves the earlier assignment completion (the foreign then).
def Route.completion : Route → V
  | .custom => .object Route.custom.result.1
  | .borrowed => .object remoteThen

def Route.shape (r : Route) : Prop :=
  r.setup ∧ Receiver r ∧
    match r with
    | .custom => (r.result.2.heap.node r.result.1 = some {prototype := some fakePrototype}) ∧
        r.completion = .object r.result.1
    | .borrowed => r.source ≠ r.result.1 ∧ r.completion = .object r.method

theorem shape (r : Route) : r.shape := by
  cases r with
  | custom => exact ⟨custom_properties,receiver _,rfl,rfl⟩
  | borrowed => exact ⟨foreign_properties,receiver _,(receiver _).2.2.2.1,rfl⟩

inductive Program where
  | reaction (route : Route) (argument : Nat) (handler : Handler)
  | all
  | getV (getter method : Text) (a b c : Nat)
  deriving Lean.ToExpr

def approved (strict : Bool) : Program → Bool
  | .reaction _ _ .empty | .all => true
  | .reaction _ _ (.raises _) => false
  | .getV g m .. => strict && Text.equal g (GeneratorMeta.ascii "number") &&
      Text.equal m (GeneratorMeta.ascii "number")

inductive Runs (strict : Bool) : Program → V → Prop where
  | reaction {r : Route} : r.shape →
      ({} : State).alloc.settle 0 (OutcomeOf (.number (.ofNat n))) =
        some (sourceState (.number (.ofNat n))) →
      Success r (.number (.ofNat n)) code → Runs strict (.reaction r n code) r.completion
  | all : All.Invoked → All.FirstValue → All.Finished → Runs strict .all (.object All.instancePair.1)
  | getV : strict = true → GetV.Sequence n m k →
      Runs strict (.getV (GeneratorMeta.ascii "number") (GeneratorMeta.ascii "number") n m k)
        (.object (GetV.promised (GetV.h2 n m)).1)

theorem approved_iff : approved strict p = true ↔ ∃ v, Runs strict p v := by
  constructor
  · cases p with
    | reaction r n c =>
      cases c with
      | raises => intro bad; cases bad
      | empty =>
        intro _
        exact ⟨_,.reaction (shape r) (source_resolved _).1 ((success_iff _ _ _).mpr rfl)⟩
    | all =>
      intro _
      exact ⟨_,.all All.invoked All.first_value All.finish⟩
    | getV g f a b c =>
      rw [approved,Bool.and_eq_true,Bool.and_eq_true,Text.equal_iff,Text.equal_iff]
      rintro ⟨⟨mode,rfl⟩,rfl⟩
      exact ⟨_,.getV mode (GetV.sequence a b c)⟩
  · rintro ⟨_,run⟩
    cases run with
    | reaction _ _ ok => cases (success_iff _ _ _).mp ok; rfl
    | all => rfl
    | getV mode _ => rw [mode]; rfl

end JsProof.Test262.SmPromiseReaction
