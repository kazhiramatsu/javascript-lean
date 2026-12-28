import Test262RegExpColumnsLoop

/-! A sequence of table replacements reuses the five var names,
always resetting the counter and flag. Reassigning either array binds
a fresh identity. Prior objects remain in the heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpColumns
open Objects
open Values (Text)
open StringFlags (Realm)
open RegExpModifier (initial)
open RegExpGlyph (Frame)

theorem Loop.preserved (ok : Loop p n r i b u last)
    (old : r.heap.node j = some o) : u.heap.node j = some o := by
  induction ok with
  | done => exact old
  | more _ _ _ _ _ ih =>
    exact ih (Heap.allocate_preserves (Heap.allocate_preserves old StringFlags.literal) _)

def accepts (t : Table) := decide (Fits t) && scan t.patterns t.subjects

structure Completed (r : Realm) (t : Table) (u : Realm) : Prop where
  sizes : Fits t
  created : Made r t
  assertions : ∃ b, Loop (pair r t) t.patterns.length (ready r t) 0 true u b ∧
    Harness.same (.flag b) (.flag true) = true
  stored : Stored u.heap (pair r t) t

theorem completed {r : Realm} (known : Frame r.heap) (ok : accepts t = true) :
    ∃ u, Completed r t u := by
  obtain ⟨size,rows⟩ := Bool.and_eq_true_iff.mp ok
  have fits := of_decide_eq_true size
  have allocated := made known fits
  obtain ⟨u,done,rest⟩ := loop allocated.stored fits rfl rfl (Nat.zero_add _) rows
  exact ⟨u,fits,allocated,⟨true,done,rfl⟩,rest⟩

abbrev Program := List Table

def check (xs : Program) := xs.all accepts

inductive Ran : Realm → Program → Realm → Prop where
  | done : Ran r [] r
  | next : Completed r t u → Ran u ts z → Ran r (t :: ts) z

theorem Ran.preserved (ok : Ran r ts z) (old : r.heap.node j = some o) :
    z.heap.node j = some o := by
  induction ok with
  | done => exact old
  | next first _ ih =>
    obtain ⟨_,iterations,_⟩ := first.assertions
    exact ih (iterations.preserved (Heap.allocate_preserves (Heap.allocate_preserves old _) _))

def Retained (h : StringScripts.World) (ts : Program) :=
  ∀ t, t ∈ ts → ∃ p : Pair, p.patterns ≠ p.subjects ∧ Stored h p t

theorem Ran.retained (ok : Ran r ts z) (frame : Frame z.heap) : Retained z.heap ts := by
  induction ok with
  | done => intro _ hit;cases hit
  | next first later ih =>
    intro t hit
    cases hit with
    | head => exact ⟨_,first.created.distinct,frame,
        later.preserved first.stored.left,later.preserved first.stored.right⟩
    | tail _ yes => exact ih frame t yes

theorem ran {r : Realm} (known : Frame r.heap) (ok : check ts = true) :
    ∃ u, Ran r ts u ∧ Frame u.heap := by
  unfold check at ok
  induction ts generalizing r with
  | nil => exact ⟨_,.done,known⟩
  | cons t ts ih =>
    rw [List.all_cons] at ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨v,now⟩ := completed known first
    obtain ⟨u,tail,frame⟩ := ih now.stored.frame rest
    exact ⟨u,.next now tail,frame⟩

def Verified (ts : Program) :=
  ∃ u, Ran initial ts u ∧ Frame u.heap ∧ Retained u.heap ts

theorem verified (ok : check ts = true) : Verified ts := by
  obtain ⟨u,steps,frame⟩ := ran RegExpGlyph.start ok
  exact ⟨u,steps,frame,steps.retained frame⟩

end JsProof.Test262.RegExpColumns
