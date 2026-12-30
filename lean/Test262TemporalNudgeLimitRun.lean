import Test262TemporalNudgeLimitInvoke

/-!
Resolve each constructor in its current heap. The second allocation
cannot reuse the first receiver, and the range error retains both.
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

def Run (strict : Bool) (r : Realm) (fn : ObjectId) (p : Program) (a b : Point) (w z : World S) :=
  ∃ i j s h,
    TemporalBuiltin.Resolved strict w.heap r.root r.ctor (.ctor p.left.family.name) ∧
    Created r w a i s ∧
    TemporalBuiltin.Resolved strict s.heap r.root r.ctor (.ctor p.right.family.name) ∧
    Created r s b j h ∧ i ≠ j ∧ Invoked strict r fn p a b i j h z ∧ w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  ∃ a b, Checked p a b ∧
    ∀ (S : Type) r fn (w : World S), Live r p.site w → Pristine r fn w →
      ∃ z, Run strict r fn p a b w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨a,b,data⟩ := checked ok
  refine ⟨a,b,data,?_⟩
  intro S r fn w live clean
  obtain ⟨i,s,one,left,ws⟩ := TemporalRound.create r w data.left.valid
  obtain ⟨j,h,two,right,sh⟩ := TemporalRound.create r s data.right.valid
  have diff : i ≠ j := by
    intro same
    have fresh := two.2.2.1
    rw [← same] at fresh
    exact present left fresh
  have wh := World.append ws sh
  obtain ⟨z,calls,hz⟩ := invoke strict (live.preserved wh) (clean.more wh) (left.more sh) right data
  refine ⟨z,i,j,s,h,TemporalBuiltin.resolved strict (.ctor live.first),one,?_,
    two,diff,calls,World.append wh hz⟩
  rw [data.settings.same]
  exact TemporalBuiltin.resolved strict (.ctor (live.preserved ws).first)

theorem realized (h : Verified strict p) :
    ∃ r fn a b, ∃ w z : World Unit, Live r p.site w ∧ Pristine r fn w ∧
      Checked p a b ∧ Run strict r fn p a b w z := by
  obtain ⟨a,b,ok,go⟩ := h
  obtain ⟨r,fn,w,live,clean⟩ := TemporalPrecision.witness p.site
  obtain ⟨z,run⟩ := go _ r fn w live clean
  exact ⟨r,fn,a,b,w,z,live,clean,ok,run⟩

end JsProof.Test262.TemporalNudgeLimit
