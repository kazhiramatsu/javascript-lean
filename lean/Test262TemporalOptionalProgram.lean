import Test262TemporalOptionalObserve

/-!
Omitted and explicit fields are converted independently. The checker
requires equal payloads before invoking the operation. Both calls run
in sequence, preserving the original bindings, and the assertion is made
in the resulting heap.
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

structure Program where
  binding : Option Fixture
  site : Site
  little : Bag
  full : Bag
  assertion : Assertion
  deriving Lean.ToExpr

def check (helpers : Bool) (p : Program) :=
  permitted p.site && TemporalInvalid.prepared p.site p.binding &&
  (if p.site.op.proto then TemporalInvalid.initialized p.site.family p.binding else p.binding.isNone) &&
  (p.assertion.helper == helpers) &&
  (convert p.site p.little).any fun v =>
    (convert p.site p.full).any fun otherValue =>
      decide (v = otherValue) && (compute p.site p.binding v).any fun out =>
        out.valid && agrees p.assertion out

structure Valid (helpers : Bool) (p : Program) (v : Payload) (out : ISO.Result) : Prop where
  supported : permitted p.site = true
  prepared : TemporalInvalid.prepared p.site p.binding = true
  binding : p.site.op.proto = true → TemporalInvalid.initialized p.site.family p.binding = true
  staticSite : p.site.op.proto = false → p.binding.isNone = true
  helper : p.assertion.helper = helpers
  little : Converted p.site p.little v
  full : Converted p.site p.full v
  operation : Computed p.site p.binding v out
  valid : out.valid = true
  assert : agrees p.assertion out = true

theorem some_hit {α : Type} {o : Option α} {f : α → Bool} (h : o.any f = true) :
    ∃ v, o = some v ∧ f v = true := by
  cases o with
  | none => cases h
  | some x => exact ⟨x,rfl,h⟩

theorem checked {helpers p} (ok : check helpers p = true) :
    ∃ v out, Valid helpers p v out := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨site,prepared⟩,arg⟩,harness⟩,all⟩ := ok
  obtain ⟨v,a,more⟩ := some_hit all
  obtain ⟨x,b,pair⟩ := some_hit more
  rw [Bool.and_eq_true,decide_eq_true_eq] at pair
  obtain ⟨rfl,op⟩ := pair
  obtain ⟨out,hit,done⟩ := some_hit op
  rw [Bool.and_eq_true] at done
  refine ⟨v,out,site,prepared,?_,?_,harness,converted a,converted b,computed hit,done.1,done.2⟩
  · intro h; rw [h] at arg; exact arg
  · intro h; rw [h] at arg; exact arg

variable {S : Type} {r : Realm} {s : Site} {b : Option Fixture}
  {w u t z : World S} {i j k : ObjectId} {xs : Bag} {v : Payload} {out : ISO.Result}
  {strict : Bool}
variable {p : Program} {helpers : Bool}

def Executed (strict : Bool) (r : Realm) (p : Program) (w t : World S) :=
  ∃ i j k a b c d v out,
    TemporalInvalid.Setup r w p.binding i a ∧
    Made r a p.little j b ∧ Made r b p.full k c ∧ j ≠ k ∧
    Call strict r p.site p.binding i j c p.little v out d ∧
    Call strict r p.site p.binding i k d p.full v out t ∧
    Stored r p.little j t ∧ Stored r p.full k t ∧ Asserted r t p.assertion out

theorem execute (strict : Bool) (live : Live r p.site w) (clean : Clean r w)
    (eq : Equality r w) (ok : Valid helpers p v out) :
    ∃ t, Executed strict r p w t ∧ w.extendsHeap t := by
  obtain ⟨i,a,init,ctx,wa⟩ := TemporalText.bound r w ok.prepared
  obtain ⟨j,b,l,first,ab⟩ := TemporalTypes.made r a p.little
  obtain ⟨k,c,f,second,bc⟩ := TemporalTypes.made r b p.full
  have separate : j ≠ k := by
    intro same
    have some := first.1
    rw [same,f.1] at some
    cases some
  have ac := World.append ab bc
  have wc := World.append wa ac
  obtain ⟨d,one,cd⟩ := call strict (live.preserved wc) (clean.preserved wc)
    ok.supported (ctx.preserved ac) ok.binding (first.preserved bc) ok.little ok.operation ok.valid
  have ad := World.append ac cd
  have wd := World.append wc cd
  obtain ⟨t,two,dt⟩ := call strict (live.preserved wd) (clean.preserved wd)
    ok.supported (ctx.preserved ad) ok.binding (second.preserved cd) ok.full ok.operation ok.valid
  obtain ⟨_,_,left⟩ := one.produced
  obtain ⟨_,before,right⟩ := two.produced
  have ct := World.append cd dt
  have wt := World.append wd dt
  have seen := observed (eq.preserved wt) ok.assert left before right
  exact ⟨_,⟨i,j,k,a,b,c,d,v,out,init,l,f,separate,one,two,first.preserved (World.append bc ct),
    second.preserved ct,seen⟩,wt⟩

structure Verified (helpers strict : Bool) (p : Program) : Prop where
  witness : ∃ v out, Valid helpers p v out
  runs : ∀ {S : Type} {r : Realm} {w : World S}, Live r p.site w → Clean r w → Equality r w →
    ∃ t, Executed strict r p w t ∧ w.extendsHeap t

theorem verified (ok : check helpers p = true) (strict : Bool) : Verified helpers strict p := by
  obtain ⟨v,out,good⟩ := checked ok
  exact ⟨⟨v,out,good⟩,fun live clean eq => execute strict live clean eq good⟩

theorem realized (ok : Verified helpers strict p) :
    ∃ r, ∃ w t : World Unit, Live r p.site w ∧ Clean r w ∧ Equality r w ∧
      Executed strict r p w t ∧ w.extendsHeap t := by
  have live := Example.live p.site
  have clean := Example.clean p.site
  have eq := Example.equality p.site
  obtain ⟨_,run,more⟩ := ok.runs live clean eq
  exact ⟨_,_,_,live,clean,eq,run,more⟩

end JsProof.Test262.TemporalOptional
