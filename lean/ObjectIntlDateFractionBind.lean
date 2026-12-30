import ObjectIntlDateFractionRows
import ObjectAssignmentClose

/-!
A yielded dense triple is destructured by exactly three value steps. There is no fourth next call when the binding is complete. IteratorClose reads an absent return on the ordinary Array Iterator prototype chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateFraction
open Iteration.Indexed (plain start read Collected)
open IteratorResult (doneKey valueKey)
open Assignment.Closing (Closed Hooks close_iff)

def triple (n i : Nat) : List Value :=
  [.primitive (.number (.ofNat i)),.object (2+i),.object (2+n+i)]

def tripleHeap (h : Heap Unit) (n i : Nat) : Heap Unit :=
  (h.allocate (ArrayJoin.Dense.array id (triple n i))).2

abbrev Next := Iteration.Indexed.World Unit

inductive Bound (layout : Iteration.Indexed.Layout) : Next → List Value → Next → Prop where
  | endAt : Bound layout w [] w
  | more : Iteration.Indexed.Step (plain layout) w (j,t) →
      read t.heap j doneKey = some (.primitive (.flag false)) →
      read t.heap j valueKey = some v →
      Bound layout t vs z → Bound layout w (v::vs) z

theorem prefixOnly {layout w xs z} (seen : Collected (S:=Unit) (plain layout) w xs z) :
    ∃ t, Bound layout w xs t := by
  induction seen with
  | stop => exact ⟨_,.endAt⟩
  | more one live value _ ih =>
    obtain ⟨t,tail⟩ := ih
    exact ⟨t,.more one live value tail⟩

theorem passive {layout w vs z} (run : Bound layout w vs z) (kind : w.cursor.kind = .value) :
    ∀ j o, w.heap.node j = some o → z.heap.node j = some o := by
  induction run with
  | endAt => exact fun _ _ hit => hit
  | more step _ _ _ ih =>
    obtain ⟨same,retained⟩ := Iteration.Indexed.Literal.passive_step step kind
    exact fun _ _ hit => ih same _ _ (retained _ _ hit)

/-- Project the array iterator instance and its three ordinary ancestors onto
    the only key inspected by IteratorClose. Internal slots remain in Next. -/
def iterator : Heap Unit :=
  ⟨[{prototype:=some 1},{prototype:=some 2},{prototype:=some 3},{}],()⟩

theorem passiveClose (hooks : Hooks Unit) : Closed hooks iterator 0 (.normal ()) (.normal (),iterator) :=
  close_iff.mp rfl

structure Destructured (n i : Nat) : Prop where
  made : Arrays.literal none ((triple n i).map some) = some (ArrayJoin.Dense.array id (triple n i))
  three : ∀ (h : Heap Unit) layout, ∃ t,
    Bound layout (start (tripleHeap h n i) h.nodes.length .value) (triple n i) t ∧
    ∀ j o, h.node j = some o → t.heap.node j = some o
  close : ∀ hooks : Hooks Unit, Closed hooks iterator 0 (.normal ()) (.normal (),iterator)

theorem destructured (n i : Nat) : Destructured n i := by
  refine ⟨rfl,?_,passiveClose⟩
  intro h layout
  obtain ⟨z,steps,_⟩ := Iteration.Indexed.Literal.dense (a:=h.nodes.length) (h:=tripleHeap h n i)
    (xs:=triple n i) layout (h.node_allocate _) (show 3 ≤ Arrays.maxLength by decide)
  obtain ⟨t,bound⟩ := prefixOnly steps
  exact ⟨t,bound,fun j o hit => passive bound rfl j o (Heap.allocate_preserves hit _)⟩

end JsProof.Objects.Intl.DateFraction
