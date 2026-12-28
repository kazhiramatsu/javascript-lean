import Test262TemporalDeltaRows

/-!
A calendar difference uses the UTC projection only. Both
declarations produce fresh objects even when their values are equal.
All tests in the table must succeed in the given Script mode.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.TemporalDelta
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open TemporalOptions (Clean)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created Args Settings)
open Rounding (Mode)
open GeneratorMeta (V key ascii unpack guarded)
open Values (Text)

variable {S : Type} {w t v z : World S} {r : Realm} {i j : ObjectId}
  {a b : Point} {m : Mode} {since hours strict : Bool}

structure Program where
  first : Input
  second : Input
  rows : List Row
  spelling : Text
  since : Bool
  hours : Bool
  deriving Repr, Lean.ToExpr

def Program.site (p : Program) : Site :=
  ⟨p.first.family,if p.since then .since else .until⟩

def check (p : Program) : Bool :=
  p.site.target.admitted && !p.rows.isEmpty && decide (p.rows.length ≤ Arrays.maxLength) &&
  match TemporalRound.prepare p.first,TemporalRound.prepare p.second,Rounding.readMode p.spelling with
  | some a,some b,some mode =>
    decide (a.offset = 0 ∧ b.offset = 0) &&
    decide (a.payload.family = b.payload.family) &&
    decide (p.spelling = ascii mode.name) &&
    p.rows.all (both p.since p.hours mode a b)
  | _,_,_ => false

structure Checked (p : Program) (a b : Point) (m : Mode) : Prop where
  listed : p.site.target.Listed
  nonempty : p.rows.isEmpty = false
  small : p.rows.length ≤ Arrays.maxLength
  first : TemporalRound.Converted p.first a
  second : TemporalRound.Converted p.second b
  mode : Rounding.readMode p.spelling = some m
  offsets : a.offset = 0 ∧ b.offset = 0
  same : a.payload.family = b.payload.family
  spelling : p.spelling = ascii m.name
  tests : p.rows.all (both p.since p.hours m a b) = true

variable {p : Program}

theorem checked (ok : check p = true) : ∃ a b m, Checked p a b m := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨listed,nonempty⟩,size⟩,more⟩ := ok
  cases x : TemporalRound.prepare p.first <;> rw [x] at more
  · cases more
  cases y : TemporalRound.prepare p.second <;> rw [y] at more
  · cases more
  cases mode : Rounding.readMode p.spelling <;> rw [mode] at more
  · cases more
  simp only [Bool.and_eq_true,decide_eq_true_eq] at more
  obtain ⟨⟨⟨clean,fam⟩,spell⟩,rest⟩ := more
  exact ⟨_,_,_,TemporalBuiltin.listed listed,nonempty,size,TemporalRound.converted x,
    TemporalRound.converted y,mode,clean,fam,spell,rest⟩

def Executed (strict : Bool) (r : Realm) (p : Program) (a b : Point) (m : Mode)
    (w z : World S) :=
  ∃ i j t v, Created r w a i t ∧ Created r t b j v ∧ i ≠ j ∧
    TemporalRound.Table r (write r) seen (Iterate strict p.since p.hours m r a b i j) p.rows v z ∧
    w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  ∃ a b m, Checked p a b m ∧ ∀ (S : Type) (r : Realm) (w : World S),
    Live r p.site w → Clean r w → ∃ z, Executed strict r p a b m w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨a,b,m,h⟩ := checked ok
  refine ⟨a,b,m,h,?_⟩
  intro S r w live clean
  obtain ⟨i,t,x,first,wt⟩ := TemporalRound.create r w h.first.valid
  obtain ⟨j,v,y,second,tv⟩ := TemporalRound.create r t h.second.valid
  have ne : i ≠ j := by
    intro eq
    have old := x.2.2.2.1
    rw [eq,y.2.2.1] at old
    cases old
  have pair : Pair r v a b i j := ⟨first.more tv,second,h.same,h.offsets⟩
  have wv := World.append wt tv
  have same : site a p.since = p.site :=
    congrArg (fun f => Site.mk f (if p.since then .since else .until)) h.first.family
  rw [← same] at live
  have along : TemporalInfinity.Along (Iterate strict p.since p.hours m r a b i j) p.rows v := by
    intro x mem u vu
    have wu := World.append wv vu
    exact iterate strict (live.preserved wu) (clean.preserved wu) (pair.more vu)
      ((Values.checked_all _ _).mp h.tests x mem)
  obtain ⟨z,run,vz⟩ := TemporalRound.table r (entries r h.tests) along h.small
  exact ⟨z,i,j,t,v,x,y,ne,run,World.append wv vz⟩

theorem realized (h : Verified strict p) :
    ∃ r a b m, ∃ w z : World Unit, Live r p.site w ∧ Clean r w ∧ Executed strict r p a b m w z := by
  obtain ⟨a,b,m,_,run⟩ := h
  have live := TemporalInvalid.Example.live p.site
  have clean : Clean TemporalInvalid.Example.realm (TemporalInvalid.Example.world p.site) :=
    ⟨{},rfl,rfl,fun _ => rfl⟩
  obtain ⟨z,done⟩ := run _ _ _ live clean
  exact ⟨_,_,_,_,_,_,live,clean,done⟩

end JsProof.Test262.TemporalDelta
