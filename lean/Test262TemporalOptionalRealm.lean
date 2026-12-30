import Test262TemporalOptionalCall

/-!
An equals assertion makes a further inherited call. Its target may be
different from the one used for the two conversions. The example supplies
the observable slots even when the original method is itself equals.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOptional
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Fixture Site Realm Live Ready)
open TemporalTypes (Bag Part Stored Clean Made Access)
open GeneratorMeta (key V ascii)
open TemporalText (Bound Fresh)
open TemporalRecord (other)

variable {S : Type} {r : Realm} {s : Site} {w t : World S}

structure Equality (r : Realm) (w : World S) : Prop where
  present : ∀ f : Family, f ≠ .duration → ∃ k, TemporalBuiltin.ValueSlot w.heap (r.prototype f) "equals" k ∧
    r.calls k = true

theorem Equality.preserved (yes : Equality r w) (more : w.extendsHeap t) : Equality r t := by
  constructor
  intro f able
  obtain ⟨k,p,ok⟩ := yes.present f able
  exact ⟨k,TemporalBrand.keeps more p,ok⟩

def Lookup (r : Realm) (w : World S) (i : ObjectId) :=
  ∃ k, r.calls k = true ∧ ∀ call, Get call w.heap i (key "equals") (.object i) 2
    (.normal (.object k),w.heap)

theorem Equality.get {f i} (yes : Equality r w) (ready : Ready r w f i) (able : f ≠ .duration) :
    Lookup r w i := by
  obtain ⟨k,⟨_,base,own⟩,fn⟩ := yes.present f able
  obtain ⟨_,_,_,_,node⟩ := ready
  exact ⟨k,fn,fun _ => ⟨_,Search.parent node rfl rfl (.own base own),Objects.Read.data⟩⟩

namespace Example
open TemporalInvalid (holder)
open TemporalInvalid.Example (box ctor)

def realm : Realm :=
  ⟨⟨0,1,2,3,fun _ => 4,5,fun i => i == 3 || i == 5 || i == 7 || i == 8⟩,6,7⟩

def proto (s : Site) := (box "equals" 8).put (key s.op.name) (.data (.object 5) true false true)

def world (s : Site) : World Unit :=
  ⟨⟨[box s.family.name 3,{}, {},ctor s,proto s,{},box "constructor" 7,{},{}],()⟩,
    fun _ => none,0⟩

theorem live (s : Site) : Live realm s (world s) := by
  refine ⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨ctor s,rfl,?_⟩,?_,rfl,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩⟩
  · unfold ctor
    cases h : s.op.proto with
    | true => rfl
    | false =>
      change (Object.put _ _ _).own (key "prototype") = _
      rw [Object.own_put_other _ (TemporalInvalid.Example.distinct s.op)]
      rfl
  · unfold holder
    cases h : s.op.proto with
    | true => exact ⟨proto s,rfl,Object.own_put _ _ _⟩
    | false =>
      refine ⟨ctor s,rfl,?_⟩
      rw [ctor,h]
      exact Object.own_put _ _ _

theorem clean (s : Site) : Clean realm (world s) := ⟨{},rfl,rfl,fun _ => rfl⟩

theorem equality (s : Site) : Equality realm (world s) := by
  constructor
  intro f _
  by_cases same : key "equals" = key s.op.name
  · refine ⟨5,⟨proto s,rfl,?_⟩,rfl⟩
    rw [same]
    exact Object.own_put _ _ _
  · refine ⟨8,⟨proto s,rfl,?_⟩,rfl⟩
    rw [proto,Object.own_put_other _ same]
    exact Object.own_put _ _ _

end Example

end JsProof.Test262.TemporalOptional
