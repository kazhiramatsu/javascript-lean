import Test262TemporalLargeShiftWalk

/-!
One input constructor and the complete case table precede the loop.
Require a nonempty body, an admitted prototype method and successful
conversion on every iteration. Exhibit a concrete pristine realm.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLargeShift
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string arrow)
open TemporalInvalid (Realm Live Site Ready Caught)
open TemporalTypes (Bag Stored Available Clean duration validDuration negateDuration)
open TemporalStringPrecision (Bound bound Saved)
open GeneratorMeta (key ascii V)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
variable {S : Type} {r : Realm} {i j k m n off a : ObjectId} {w t z h u : World S}
variable {strict sub : Bool} {row : Row} {ns rows : List Row} {p : Program}
variable {vs : List V} {val : V} {v : Payload}
open TemporalShiftError (site)
open Constrain (Form observe overflow)

def check (p : Program) :=
  p.site.target.admitted && !p.rows.isEmpty && decide (p.rows.length ≤ Arrays.maxLength) &&
    p.receiver.evaluate.any fun v => p.rows.all (Row.ok v p.sub)

structure Checked (p : Program) (v : Payload) : Prop where
  method : p.site.target.admitted = true
  nonempty : p.rows.isEmpty = false
  limited : p.rows.length ≤ Arrays.maxLength
  input : p.receiver.evaluate = some v
  family : v.family = p.receiver.family
  proofs : p.rows.all (Row.ok v p.sub) = true

theorem checked (ok : check p = true) : ∃ v, Checked p v := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at ok
  cases input : p.receiver.evaluate <;> rw [input] at ok
  · cases ok.2
  exact ⟨_,ok.1.1.1,ok.1.1.2,ok.1.2,input,(TemporalConstruct.valid input).2.2.1,ok.2⟩

def Run (strict : Bool) (r : Realm) (p : Program) (v : Payload) (w z : World S) :=
  ∃ i a vs t h u,
    TemporalBuiltin.Resolved strict w.heap r.root r.ctor (.ctor p.receiver.family.name) ∧
    TemporalInvalid.New r w p.receiver i t ∧ Bound strict "instance" (.object i) ∧
    Rows r t p.rows vs h ∧ TemporalTypes.Literal r h vs a u ∧
    Bound strict "cases" (.object a) ∧ Context r p.sub v i u ∧
    Walk strict r p.sub v i a vs.length u 0 p.rows z ∧ w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  ∃ v, Checked p v ∧ ∀ (S : Type) r (w : World S), Live r p.site w → Clean r w →
    ∃ z, Run strict r p v w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨v,good⟩ := checked ok
  refine ⟨v,good,?_⟩
  intro S r w live clean
  have allowed : TemporalInvalid.appropriate p.receiver.family p.receiver = true := by
    rw [TemporalInvalid.appropriate,good.input]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,rfl⟩
  obtain ⟨i,t,made,ready,wt⟩ := TemporalInvalid.new_value r w allowed
  have saved : Saved r t v i := by
    obtain ⟨_,hit,_,_,record⟩ := made
    rw [good.input] at hit
    cases hit
    rw [← good.family] at ready
    exact ⟨ready,record.2.2.2.1⟩
  obtain ⟨vs,h,rows,staged,size,th⟩ := createTable r t p.rows
  have small : vs.length ≤ Arrays.maxLength := size.symm ▸ good.limited
  obtain ⟨a,u,table,items,hu⟩ := TemporalTypes.literal r h small
  have tu := World.append th hu
  have wu := World.append wt tu
  have present : Live r (site v.family p.sub) w := by rw [good.family]; exact live
  have ctx : Context r p.sub v i u :=
    ⟨present.preserved wu,clean.preserved wu,saved.keep tu⟩
  obtain ⟨z,steps,uz⟩ := walk strict ctx (staged.keep hu) items good.proofs
  exact ⟨_,i,a,vs,t,h,u,TemporalBuiltin.resolved strict (.ctor live.first),made,
    bound _ _ _,rows,table,bound _ _ _,ctx,steps,World.append wu uz⟩

open TemporalInvalid.Example in
theorem realized (h : Verified strict p) :
    ∃ r v, ∃ w z : World Unit, Live r p.site w ∧ Clean r w ∧ Checked p v ∧ Run strict r p v w z := by
  obtain ⟨v,checked,go⟩ := h
  have clean : Clean realm (world p.site) := ⟨{},rfl,rfl,fun _ => rfl⟩
  obtain ⟨z,run⟩ := go _ _ _ (live p.site) clean
  exact ⟨_,_,_,_,live p.site,clean,checked,run⟩

end JsProof.Test262.TemporalLargeShift
