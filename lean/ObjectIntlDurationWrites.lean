import ObjectIntlDurationPeel
import ObjectIntlDurationFrame

/-!
Updates of smaller units are simple assignments on a spread result,
not reads followed by writes. The first computed property and the
one-nanosecond override are literal definitions preserving key positions.
The +1 expression reads the original maximum, separately from its copy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration
set_option exponentiation.threshold 4096
open Values (Number)
open Digits.Access (literal)
open Options (field)
open JsProof.Test262
variable {h t : Store} {i : ObjectId} {p : Parts} {k : Axis}

def replace (x : Axis → Value) (k : Axis) (v : Value) (j : Axis) :=
  if j = k then v else x j

theorem replace_at (x : Axis → Value) (k : Axis) (v : Value) (ok : k ∈ sequence) :
    (shape x).put (field k.name) (.fresh v) = shape (replace x k v) := by
  unfold sequence at ok
  repeat' first | rfl | cases ‹List.Mem (α:=Axis) _ _›

theorem insert_at (p : Parts) (k : Axis) (n : Nat) (ok : k ∈ sequence) :
    (literal (p.bag false)).put (field k.name) (.fresh (.primitive (.number (.ofNat n)))) =
      literal ((p.set k n).bag false) := by
  rw [assembled,replace_at _ _ _ ok,assembled]
  cases k <;> rfl

theorem active {k : Axis} (pos : 0 < k.scale) : k ∈ sequence := by
  cases k <;> first | decide | exact False.elim (Nat.lt_irrefl 0 pos)

inductive Writes (call : Calls Unit) (i : ObjectId) :
    Store → State → List Axis → Store → Prop where
  | done {h : Store} : Writes call i h s [] h
  | next {h u t : Store} {s : State} {k : Axis} :
      set call h i (field k.name) (.primitive (.number (.ofNat (s.amount k)))) (.object i) 1 =
        some (.normal true,u) →
      (∀ j, j ≠ i → u.node j = h.node j) →
      Writes call i u (s.step k) ks t → Writes call i h s (k::ks) t

theorem Writes.kept {call i h s ks t} (ops : Writes call i h s ks t)
    (j : ObjectId) (other : j ≠ i) : t.node j = h.node j := by
  induction ops with
  | done => rfl
  | next _ kept _ ih => exact ih.trans (kept j other)

theorem Deposits.execute (call : Calls Unit) {s ks z} (run : Deposits s ks z)
    (node : h.node i = some (literal (s.parts.bag false))) :
    ∃ t, Writes call i h s ks t ∧ t.node i = some (literal (z.parts.bag false)) := by
  induction run generalizing h with
  | done _ => exact ⟨_,.done,node⟩
  | @next s k ks z placed more ih =>
    have step := update call node (property s.parts false (active placed.scale))
      (.primitive (.number (.ofNat (s.amount k))))
    have live := Heap.node_setNode node ((literal (s.parts.bag false)).put (field k.name)
      (.fresh (.primitive (.number (.ofNat (s.amount k))))))
    rw [insert_at _ _ _ (active placed.scale)] at live
    rw [insert_at _ _ _ (active placed.scale)] at step
    obtain ⟨t,tail,n⟩ := ih live
    exact ⟨t,.next step.write step.kept tail,n⟩

structure Bump (h : Store) (i : ObjectId) (p : Parts) : Prop where
  source : Spread h i p
  read : ∀ call, Get call h i (field "nanoseconds") (.object i) 1
    (.normal (p.value false .nanoseconds),h)
  addition : JSONDecimal.Adds (.ofNat (p.read .nanoseconds)) (.ofNat 1)
    (.ofNat (p.read .nanoseconds + 1))
  overwritten : (literal (p.bag false)).put (field "nanoseconds")
    (.fresh (p.bump.value false .nanoseconds)) = literal (p.bump.bag false)
  result : (extend h (p.bump.bag false)).node h.nodes.length = some (literal (p.bump.bag false))

theorem larger (root : h.node 0 = some {}) (start : h.node i = some (literal (p.bag false)))
    (room : p.read .nanoseconds + 1 ≤ 2^53) : Bump h i p :=
  ⟨spread root start,fun _ => ⟨_,.own start (property p false (k:=.nanoseconds) (by decide)),.data⟩,
    increment room,insert_at p .nanoseconds _ (by decide),h.node_allocate _⟩

end JsProof.Objects.Intl.Duration
