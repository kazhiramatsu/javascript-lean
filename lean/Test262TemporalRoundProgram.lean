import Test262TemporalRoundInvoke

/-!
The input constructor and mode binding are shared across all rows.
The mode spelling must agree with the selected option reader.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.TemporalRound
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open TemporalOptions (Clean Visible fieldKey)
open TemporalConstruct (Input Literal)
open Rounding (Mode)
open GeneratorMeta (V key ascii unpack guarded)
open Values (Text)

variable {S : Type} {w v z : World S} {r : Realm} {i j : ObjectId} {f : Family}
  {m : Mode} {u : Objects.Temporal.Options.Measure} {strict : Bool}

structure Program where
  input : Input
  rows : List Row
  spelling : Text
  view : View
  deriving Repr, Lean.ToExpr

def Program.site (b : Program) : Site := ⟨b.input.family,.round⟩
def View.helper (v : View) := decide (v ≠ .epoch)

def check (helpers : Bool) (b : Program) : Bool :=
  decide (b.view.helper = helpers) && b.site.target.admitted &&
    !b.rows.isEmpty && decide (b.rows.length ≤ Arrays.maxLength) &&
    match prepare b.input,Rounding.readMode b.spelling with
    | some p,some mode =>
      decide (b.spelling = ascii mode.name) &&
        b.rows.all (fun x => x.target.small && test p b.view mode x)
    | _,_ => false

variable {helpers : Bool} {b : Program} {p : Point}

structure Checked (helpers : Bool) (b : Program) (p : Point) (m : Mode) : Prop where
  includes : b.view.helper = helpers
  listed : b.site.target.Listed
  notEmpty : b.rows.isEmpty = false
  small : b.rows.length ≤ Arrays.maxLength
  constructorOK : Converted b.input p
  mode : Rounding.readMode b.spelling = some m
  spelling : b.spelling = ascii m.name
  tests : ∀ x, x ∈ b.rows → x.target.small = true ∧ test p b.view m x = true

theorem checked (ok : check helpers b = true) : ∃ p m, Checked helpers b p m := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨incl,admitSite⟩,rows⟩,size⟩,more⟩ := ok
  cases init : prepare b.input <;> rw [init] at more
  · cases more
  cases mode : Rounding.readMode b.spelling <;> rw [mode] at more
  · cases more
  obtain ⟨spell,casesOK⟩ := Bool.and_eq_true_iff.mp more
  refine ⟨_,_,incl,TemporalBuiltin.listed admitSite,rows,size,converted init,mode,
    of_decide_eq_true spell,?_⟩
  intro x mem
  exact Bool.and_eq_true_iff.mp ((Values.checked_all _ _).mp casesOK x mem)

def Executed (strict : Bool) (r : Realm) (b : Program) (p : Point) (m : Mode) (w z : World S) :=
  ∃ i v, Created r w p i v ∧ Table r (rowWrite r) rowView
    (Call strict r p i b.view m) b.rows v z ∧ w.extendsHeap z

def Verified (helpers strict : Bool) (b : Program) :=
  ∃ p m, Checked helpers b p m ∧ ∀ (S : Type) (r : Realm) (w : World S),
    Live r b.site w → Clean r w → ∃ z, Executed strict r b p m w z

theorem verified (ok : check helpers b = true) (strict : Bool) : Verified helpers strict b := by
  obtain ⟨p,m,h⟩ := checked ok
  refine ⟨p,m,h,?_⟩
  intro S r w live clean
  obtain ⟨i,v,init,receiver,wv⟩ := create r w h.constructorOK.valid
  have same : p.site = b.site := congrArg (fun f => Site.mk f .round) h.constructorOK.family
  rw [← same] at live
  have along : TemporalInfinity.Along (Call strict r p i b.view m) b.rows v := by
    intro x mem t vt
    have wt := World.append wv vt
    exact call strict (live.preserved wt) (clean.preserved wt)
      (receiver.more vt) (h.tests x mem).2
  obtain ⟨z,run,vz⟩ := table r (entries r (fun x mem => (h.tests x mem).1)) along h.small
  exact ⟨z,i,v,init,run,World.append wv vz⟩

theorem realized (h : Verified helpers strict b) :
    ∃ r p m, ∃ w z : World Unit, Live r b.site w ∧ Clean r w ∧ Executed strict r b p m w z := by
  obtain ⟨p,m,_,run⟩ := h
  have live := TemporalInvalid.Example.live b.site
  have clean : Clean TemporalInvalid.Example.realm (TemporalInvalid.Example.world b.site) :=
    ⟨{},rfl,rfl,fun _ => rfl⟩
  obtain ⟨z,done⟩ := run _ _ _ live clean
  exact ⟨_,_,_,_,_,live,clean,done⟩

end JsProof.Test262.TemporalRound
