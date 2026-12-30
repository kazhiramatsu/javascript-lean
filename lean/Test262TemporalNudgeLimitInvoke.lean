import Test262TemporalNudgeLimitBindings

/-!
Bind both operands and the fresh options object. Preserve both payloads
through the failed nudge and validate the caught error's constructor.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNudgeLimit
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string arrow)
open TemporalInvalid (Site Realm Live Ready Caught)
open TemporalPrecision (Pristine Bag Seen)
open TemporalRound (Point Held Created Converted)
open Objects.Temporal.Options (Field Measure Step)
open GeneratorMeta (ascii key V)
open Objects.Temporal.NudgeLimit (largest Failed)
open TopLevel (Env globalWrite)
variable {p : Program} {a b : Point} {r : Realm} {fn i j k : ObjectId}
variable {S : Type} {strict : Bool} {w t z h : World S}

theorem member (p : Program) : p.site.op.proto = true := by
  unfold Program.site
  cases p.since <;> rfl

structure Invoked (strict : Bool) (r : Realm) (fn : ObjectId) (p : Program) (a b : Point)
    (i j : ObjectId) (w z : World S) : Prop where
  method : TemporalInvalid.MemberLookup r p.site w i
  callable : r.calls r.fn = true
  input : ∃ k, w.heap.node k = none ∧ k = w.heap.nodes.length ∧
    w.heap.node i ≠ none ∧ w.heap.node j ≠ none ∧
    ScriptVars strict i j k ∧
    ∃ t, t = w.push (p.bag.object r fn) none ∧
      TemporalInvalid.Enters p.site t i [.object j,.object k] ∧
      Held r t a i ∧ Held r t b j ∧ Access t k p ∧
      Checked p a b ∧ Caught r t z
  left : Held r z a i
  right : Held r z b j

theorem present (held : Held r w a i) : w.heap.node i ≠ none := by
  obtain ⟨_,_,_,_,node⟩ := held.ready
  rw [node]
  intro h
  cases h

theorem invoke (strict : Bool) (live : Live r p.site w) (clean : Pristine r fn w)
    (left : Held r w a i) (right : Held r w b j) (data : Checked p a b) :
    ∃ z, Invoked strict r fn p a b i j w z ∧ w.extendsHeap z := by
  have ready : Ready r w p.site.family i := by
    change Ready r w p.left.family i
    rw [← data.left.family]
    exact left.ready
  obtain ⟨fresh,node,_,ext⟩ := World.push_state w (p.bag.object r fn) none
  have seen := TemporalPrecision.visible (clean.more ext) (b := p.bag) node
  obtain ⟨z,caught,finish⟩ := TemporalInvalid.caught (live.preserved ext)
  have wz := World.append ext finish
  exact ⟨z,⟨ready.method live (member p),live.callable,
    ⟨_,fresh,rfl,present left,present right,bindings _ _ _ _,
      _,rfl,TemporalInvalid.enters (ready.preserved ext) _,left.more ext,right.more ext,
      access seen,data,caught⟩,left.more wz,right.more wz⟩,wz⟩

end JsProof.Test262.TemporalNudgeLimit
