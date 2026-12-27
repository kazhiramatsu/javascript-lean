import Test262YieldSpreadState

/-!
Script observations imply equality or disequality of the evaluated operands, equality of dense cell lists, array branding, or absence of a concrete own descriptor. Reading a private generator always uses its branded receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldSpread
open Values Objects

theorem compare_iff {xs ys : Cells} : compareArray xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | cons => exact ⟨fun eq => (by cases eq),fun eq => (by cases eq)⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨fun eq => (by cases eq),fun eq => (by cases eq)⟩
    | cons y ys =>
      rw [compareArray,Bool.and_eq_true,Test262.Properties.same_iff,ih]
      constructor
      · rintro ⟨rfl,rfl⟩; rfl
      · intro eq; cases eq; exact ⟨rfl,rfl⟩

theorem comparison {x y : V} {expected : Bool}
    (hit : (Test262.Properties.same x y == expected) = true) : (x = y ↔ expected = true) := by
  rw [← Test262.Properties.same_iff]
  cases expected <;> cases h : Test262.Properties.same x y <;> rw [h] at hit <;> cases hit <;> exact Iff.rfl

def Absent (s : State) (p : Probe) (i : ObjectId) : Prop :=
  ∃ hidden o, s.binding.path = .hidden hidden ∧ hidden.target p = some i ∧
    s.data.heap.node i = some o ∧ o.own (.string p.key) = none

inductive Verified (s : State) : Test → Event → Prop where
  | same {a b : Term} : a.eval s = some x → b.eval s = some y → (x = y ↔ expected = true) →
    Verified s (.same expected a b) (.same expected x y)
  | array {a : Term} : a.eval s = some (.object i) → s.data.arrays.contains i = true →
    Verified s (.isArray a) (.isArray i)
  | compare {a b : Term} : a.eval s = some (.object i) → b.eval s = some (.object j) →
    s.data.dense i = some vs → s.data.dense j = some vs →
    Verified s (.compareArray a b) (.compareArray i j vs)
  | absent : Absent s p i → Verified s (.absent p) (.absent i p.key)

theorem probe_verified {s p ev} (ok : Probe.check s p = some ev) :
    Verified s (.absent p) ev := by
  rw [Probe.check] at ok
  obtain ⟨i,ran,ok⟩ := unpack ok
  cases ok
  exact .absent (absent_private ran)

theorem verified {s t ev} (ok : Test.check s t = some ev) : Verified s t ev := by
  cases t with
  | same expected a b =>
    rw [Test.check] at ok
    obtain ⟨x,left,ok⟩ := unpack ok
    obtain ⟨y,right,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    cases ok
    exact .same left right (comparison (allowed same))
  | isArray a =>
    rw [Test.check] at ok
    obtain ⟨x,left,ok⟩ := unpack ok
    cases x with
    | primitive | symbol => cases ok
    | object i =>
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok
      exact .array left (allowed hit)
  | compareArray a b =>
    rw [Test.check] at ok
    obtain ⟨x,left,ok⟩ := unpack ok
    cases x with
    | primitive | symbol => cases ok
    | object i =>
      obtain ⟨y,right,ok⟩ := unpack ok
      cases y with
      | primitive | symbol => cases ok
      | object j =>
        obtain ⟨xs,xsRead,ok⟩ := unpack ok
        obtain ⟨ys,ysRead,ok⟩ := unpack ok
        obtain ⟨_,hit,ok⟩ := unpack ok
        cases ok
        cases compare_iff.mp (allowed hit)
        exact .compare left right xsRead ysRead
  | absent => exact probe_verified ok

def Launched (s t : State) : Prop :=
  s.binding.select s.data.heap = some t.data.heap ∧
    t = {s with data := {s.data with heap := t.data.heap}} ∧
    ∀ hidden, s.binding.path = .hidden hidden →
      PrivateRead hidden s.binding.fn s.data.heap t.data.heap

theorem launched {s t} (ok : State.launch s = some t) : Launched s t := by
  rw [State.launch] at ok
  obtain ⟨h,read,ok⟩ := unpack ok
  cases ok
  refine ⟨read,rfl,?_⟩
  intro hidden path
  rw [Binding.select,path] at read
  exact private_read read

def pre (s : State) : List Probe → Option (List Event)
  | [] => some []
  | p :: ps => do
    let ev ← p.check s
    return ev :: (← pre s ps)

inductive CheckedBefore (s : State) : List Probe → List Event → Prop where
  | done : CheckedBefore s [] []
  | more : Verified s (.absent p) ev → CheckedBefore s ps tail →
    CheckedBefore s (p :: ps) (ev :: tail)

theorem checked_before {s ps es} (ok : pre s ps = some es) : CheckedBefore s ps es := by
  induction ps generalizing es with
  | nil => cases ok; exact .done
  | cons p ps ih =>
    rw [pre] at ok
    obtain ⟨ev,hit,ok⟩ := unpack ok
    obtain ⟨tail,ran,ok⟩ := unpack ok
    cases ok
    exact .more (probe_verified hit) (ih ran)
end JsProof.Test262.YieldSpread
