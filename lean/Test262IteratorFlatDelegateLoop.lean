import Test262IteratorFlatDelegateRun

/-! Interleave live array iteration with the actual requests on
the helper. The final request occurs only after the loop exits. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorFlatDelegate
open Objects Iteration
open GeneratorMeta (V num guarded)
open IteratorMapped (Read)
open IteratorTrace (Memory Cell arrayProto root valuesFn)
open IteratorPlan (staticRead static_get)
open IteratorResult (valueKey doneKey)

def layout : Indexed.Layout := ⟨root,arrayProto⟩
abbrev World := Indexed.World Cell

def walk (a : Active) (b : Bool) (w : World) : List V → Option Memory
  | [] => do
    let (j,t) ← Indexed.next (Indexed.plain layout) w
    guard (decide (Indexed.read t.heap j doneKey = some (.primitive (.flag true))))
    return t.heap
  | v::vs => do
    let (j,t) ← Indexed.next (Indexed.plain layout) w
    guard (decide (Indexed.read t.heap j doneKey = some (.primitive (.flag false))))
    guard (decide (Indexed.read t.heap j valueKey = some v))
    let u ← one a t.heap v b
    walk a b {t with heap := u} vs

inductive Walk (a : Active) (b : Bool) : World → List V → Memory → Prop where
  | stop : Indexed.Step (Indexed.plain layout) w (j,t) →
    Indexed.read t.heap j doneKey = some (.primitive (.flag true)) → Walk a b w [] t.heap
  | more : Indexed.Step (Indexed.plain layout) w (j,t) →
    Indexed.read t.heap j doneKey = some (.primitive (.flag false)) →
    Indexed.read t.heap j valueKey = some v → Checked a t.heap v b u →
    Walk a b {t with heap := u} vs z → Walk a b w (v::vs) z

theorem walked {a b w xs z} (ok : walk a b w xs = some z) : Walk a b w xs z := by
  induction xs generalizing w with
  | nil =>
    rw [walk] at ok
    obtain ⟨⟨j,t⟩,stepped,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,done_,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact .stop (Indexed.step_iff.mp stepped) (of_decide_eq_true (guarded done_))
  | cons v vs ih =>
    rw [walk] at ok
    obtain ⟨⟨j,t⟩,stepped,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,notDone,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,got,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,ran,rest⟩ := Assign.bind_some_iff.mp rest
    exact .more (Indexed.step_iff.mp stepped) (of_decide_eq_true (guarded notDone))
      (of_decide_eq_true (guarded got)) (checked ran) (ih rest)

def run (p : Program) : Option Memory := do
  let (a,h) ← enter p
  let (i,t) ← IteratorMapped.literal h p.expected
  guard (decide (staticRead t i IteratorStream.iteratorKey = some (.object valuesFn)))
  let u ← walk a p.activeDone (Indexed.start t i .value) (p.expected.map num)
  one a u (.primitive p.lastValue) p.lastDone

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ a h i t u z, Entered p a h ∧ IteratorMapped.Literal h p.expected i t ∧
    Read t i IteratorStream.iteratorKey (.object valuesFn) ∧
    Walk a p.activeDone (Indexed.start t i .value) (p.expected.map num) u ∧
    Checked a u (.primitive p.lastValue) p.lastDone z

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok; cases ok
  | some z =>
    unfold run at hit
    obtain ⟨⟨a,h⟩,ready,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨i,t⟩,lit,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,read_,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨u,partialRun,last⟩ := Assign.bind_some_iff.mp rest
    exact ⟨a,h,i,t,u,z,entered ready,IteratorMapped.allocated lit,
      static_get (of_decide_eq_true (guarded read_)),walked partialRun,checked last⟩

end JsProof.Test262.IteratorFlatDelegate
