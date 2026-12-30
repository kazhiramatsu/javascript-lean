import ObjectIntlDurationParts

/-!
Copy-and-negate visits the seven fresh writable properties in own-key
order. Each operation reads and writes the same object. The same proof
works for strict assignment because every ordinary Set succeeds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration
open Values (Number)
open JsProof.Test262
open Digits.Access (literal)
open Options (field)

variable {h : Store} {i : ObjectId} {o : Object} {p : Parts}

structure Update (call : Calls Unit) (h : Store) (i : ObjectId)
    (k : Axis) (x y : Value) (t : Store) : Prop where
  read : Get call h i (field k.name) (.object i) 1 (.normal x,h)
  write : set call h i (field k.name) y (.object i) 1 = some (.normal true,t)
  kept : ∀ j, j ≠ i → t.node j = h.node j

theorem update (call : Calls Unit) (ok : h.node i = some o)
    {k : Axis} {x : Value} (old : o.own (field k.name) = some (.fresh x)) (y : Value) :
    Update call h i k x y (h.setNode i (o.put (field k.name) (.fresh y))) := by
  refine ⟨⟨_,.own ok old,.data⟩,?_,fun _ ne => Heap.node_setNode_other _ ne _⟩
  have find : Search h i (field k.name) 1 (some ⟨i,.fresh x⟩) := .own ok old
  rw [set,find.run]
  change writeData h (field k.name) y (.object i) = _
  rw [writeData,ok]
  dsimp only
  rw [Object.replacement,old]
  rfl

def shape (v : Axis → Value) : Object :=
  {prototype:=some 0, properties:=[(field "days",.fresh (v .days)),(field "hours",.fresh (v .hours)),
    (field "minutes",.fresh (v .minutes)),(field "seconds",.fresh (v .seconds)),
    (field "milliseconds",.fresh (v .milliseconds)),(field "microseconds",.fresh (v .microseconds)),
    (field "nanoseconds",.fresh (v .nanoseconds))] }

theorem assembled (p : Parts) (neg : Bool) :
    literal (p.bag neg) = shape (p.value neg) := rfl

inductive Chain (call : Calls Unit) (x y : Axis → Value) (i : ObjectId) :
    Store → List Axis → Store → Prop where
  | done {h : Store} : Chain call x y i h [] h
  | next {h : Store} : Update call h i k (x k) (y k) u →
      Chain call x y i u ks t → Chain call x y i h (k::ks) t

inductive Replaced (x y : Axis → Value) : Object → List Axis → Object → Prop where
  | done {o : Object} : Replaced x y o [] o
  | next {o : Object} {k : Axis} {ks} {t : Object} :
      o.own (field k.name) = some (.fresh (x k)) →
      Replaced x y (o.put (field k.name) (.fresh (y k))) ks t →
      Replaced x y o (k::ks) t

theorem Replaced.execute (call : Calls Unit)
    {ks} {u : Object} {x y} (steps : Replaced x y o ks u) (start : h.node i = some o) :
    ∃ t, Chain call x y i h ks t ∧ t.node i = some u := by
  induction steps generalizing h with
  | done => exact ⟨_,.done,start⟩
  | @next o k ks t read rest ih =>
    obtain ⟨_,tail,end_⟩ := ih (Heap.node_setNode start _)
    exact ⟨_,.next (update call start read _) tail,end_⟩

theorem replaced (x y : Axis → Value) :
    Replaced x y (shape x) sequence (shape y) := by
  unfold sequence
  refine .next rfl (.next rfl (.next rfl (.next rfl (.next rfl (.next rfl (.next rfl .done))))))

theorem reversal (p : Parts) :
    Replaced (p.value false) (p.value true) (literal (p.bag false))
      sequence (literal (p.bag true)) := by
  rw [assembled,assembled]
  exact replaced _ _

end JsProof.Objects.Intl.Duration
