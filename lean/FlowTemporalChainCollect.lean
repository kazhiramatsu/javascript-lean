import FlowTemporalChainEntry

/-!
Compute pair identities from the current heap. A canonical outer
array clears the new internal slot. The original entries relation
projects only the outer heap, so the unrestricted trace may record
unobserved fields. No note can replace any object or event.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalChainComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}
open TemporalWith (Plan)
open TemporalChain (Assertion)
variable {ctx : TemporalChain.Program} {x : Assertion} {xs ys : List Assertion}
  {name : String} {ref src h : ObjectId} {extra : Option ObjectId} {other : Option Fields}
  {original : DateValue}

open TemporalChain (dense firstKey lastKey table)
variable {exactSlots : Bool}

def output (r : TemporalMerge.Realm) (id : ObjectId) (extra : Option ObjectId)
    (w : World S) : World S :=
  let x := w.heap.nodes.length
  let u := w.push (pair r firstKey id) none
  match extra with
  | none => u.push (dense r [.object x]) none
  | some h =>
    let y := u.heap.nodes.length
    let m := u.push (pair r lastKey h) none
    m.push (dense r [.object x,.object y]) none

def entries (r : TemporalMerge.Realm) (i id : ObjectId) (extra : Option ObjectId)
    (exactSlots : Bool) : Plan S :=
  capture fun w _ =>
    let x := w.heap.nodes.length
    match extra with
    | none =>
      snapshot i [.string firstKey] <|
        seq (entry r i firstKey id) (list r [.object x] exactSlots)
    | some h =>
      snapshot i [.string firstKey,.string lastKey] <|
        seq (entry r i firstKey id) <|
          capture fun u _ =>
            seq (entry r i lastKey h) (list r [.object x,.object u.heap.nodes.length] exactSlots)

theorem collected (node : w.heap.node i = some (table r id extra)) :
    Pass (entries r i id extra exactSlots) w a t b ↔
      (if exactSlots then t = output r id extra w else t.heap = (output r id extra w).heap) ∧ b = a := by
  rw [entries,capture_iff]
  cases extra with
  | none =>
    dsimp only
    rw [snapshot_iff node,and_iff_right (by rfl),seq_iff]
    let u := w.push (pair r firstKey id) none
    have eq : (∃ m l, Pass (entry r i firstKey id) w a m l ∧
        Pass (list r [.object w.heap.nodes.length] exactSlots) m l t b) ↔
        Pass (list r [.object w.heap.nodes.length] exactSlots) u a t b := by
      constructor
      · rintro ⟨m,l,one,last⟩
        obtain ⟨_,rfl,rfl⟩ := (entry_iff node).mp one
        exact last
      · intro last
        exact ⟨u,a,(entry_iff node).mpr ⟨by rfl,rfl,rfl⟩,last⟩
    rw [eq]
    cases exactSlots
    · exact list_iff rfl
    · exact list_result rfl
  | some h =>
    dsimp only
    rw [snapshot_iff node,and_iff_right (by rfl),seq_iff]
    let u := w.push (pair r firstKey id) none
    let vs : List V := [.object w.heap.nodes.length,.object u.heap.nodes.length]
    have node' := ((w.push_preserves (pair r firstKey id) none).2 _ _ node).1
    let m := u.push (pair r lastKey h) none
    have hit : Pass (list r vs exactSlots) m a t b ↔
        (if exactSlots then t = output r id (some h) w
         else t.heap = (output r id (some h) w).heap) ∧ b = a := by
      cases exactSlots
      · exact list_iff rfl
      · exact list_result rfl
    refine Iff.trans ?_ hit
    constructor
    · rintro ⟨u',l,one,rest⟩
      obtain ⟨_,rfl,rfl⟩ := (entry_iff node).mp one
      obtain ⟨m',n,two,last⟩ := seq_iff.mp (capture_iff.mp rest)
      obtain ⟨_,rfl,rfl⟩ := (entry_iff node').mp two
      exact last
    · intro last
      exact ⟨u,a,(entry_iff node).mpr ⟨by rfl,rfl,rfl⟩,capture_iff.mpr (seq_iff.mpr
        ⟨m,a,(entry_iff node').mpr ⟨by rfl,rfl,rfl⟩,last⟩)⟩

theorem canonical_entries (node : w.heap.node i = some (table r id extra)) :
    Pass (entries r i id extra true) w a (output r id extra w) a :=
  (collected node).mpr ⟨rfl,rfl⟩

end JsProof.Test262.TemporalChainComposition
