import Test262TemporalShorthandCall

/-!
The guarded method returns normally, so finally must delete every
property, retain the original array, and preserve the method result.
The thrown diagnostic is unreachable because no inherited Get occurs.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShorthand
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Live Site MemberLookup Enters)
open TemporalPrecision (Pristine Bag Seen)
open TemporalOptions (fieldKey)
open TemporalStringPrecision (Bound bound)
open TemporalLex (Reader take word string arrow)
open Objects.Temporal.Options (Measure Group Field)
open Resolution (singular plural names guard_true)
open TemporalInvalid (Op)
open TemporalRoundUnits (Added)

structure Program where
  shape : Shape
  input : Input
  deriving Lean.ToExpr

def Program.site (p : Program) := p.shape.site p.input.family

def check (p : Program) : Bool :=
  p.site.target.admitted && (TemporalRound.prepare p.input).any (passes p.shape)

open TemporalTypes (Walk)

structure Execution (strict : Bool) (q : Shape) (x : Input) (out : V) (t : World Unit) : Prop where
  array : TemporalTypes.Literal realm (q.origin x.family) q.items 8 (q.start x.family)
  binding : Bound strict "props" (.object 8)
  attach : Walk putField 8 q.items.length (q.start x.family) 0 q.items (q.active x.family)
  getters : Armed (q.active x.family) 9 q.props
  body : ∃ p i w z, TemporalRound.Converted x p ∧
    Created realm (q.active x.family) p i w ∧ Bound strict "instance" (.object i) ∧
    Call strict q p w i out z ∧ z.heap.node 1 = some q.poison ∧
    Walk (dropField strict) 8 q.items.length z 0 q.items t ∧ Cleans strict z q.props t
  original : (q.origin x.family).heap.node 1 = some {}
  restored : t.heap.node 1 = some {}
  same : t.heap.node 8 = some q.table

def Verified (strict : Bool) (p : Program) :=
  p.site.target.Listed ∧ ∃ out t, Execution strict p.shape p.input out t

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨listed,ok⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨TemporalBuiltin.listed listed,?_⟩
  let q := p.shape
  let f := p.input.family
  let active := q.active f
  have table : (q.start f).heap.node 8 = some q.table := by rfl
  obtain ⟨attach,kept⟩ := (installation (installed q f)).loop table (initial q)
  cases h : TemporalRound.prepare p.input with
  | none => rw [h] at ok; cases ok
  | some x =>
    rw [h] at ok
    have converted := TemporalRound.converted h
    obtain ⟨r,a⟩ := answer (q := q) (p := x) ok
    obtain ⟨i,w,made,held,first⟩ := TemporalRound.create realm active converted.valid
    have live : Live realm (q.site x.payload.family) w := by
      rw [converted.family]
      exact (available q f).preserved first
    obtain ⟨out,z,call,second⟩ := called strict held live a
    have ext := World.append first second
    have node := (ext.2 _ _ (poisoned q f)).1
    obtain ⟨t,clean,last⟩ := restored strict node
    obtain ⟨walk,final⟩ := (deletion clean).loop (ext.2 _ _ kept).1 (initial q)
    exact ⟨out,t,literal _ _,bound _ _ _,attach,armed _ _,
      ⟨_,_,_,_,converted,made,bound _ _ _,call,node,walk,clean⟩,rfl,last,final⟩

end JsProof.Test262.TemporalShorthand
