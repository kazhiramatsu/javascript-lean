import Test262TemporalOffsetRead
import Test262TemporalOffsetLoop

/-!
The ordinary loop and throwing loop share one world and one optional
constructor. A between-loop declaration allocates only after the
second array. Every attempted compare evaluates its other argument
before the rejected conversion can reach its parse continuation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalOffset
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Ready Live)

open Values (Text)
open TemporalInvalid (Shared Setup)
variable {S : Type} {r : Realm} {w t : World S} {p : Program}
  {i a : ObjectId} {strict helpers : Bool}

def Successful (strict : Bool) (r : Realm) (p : Program) (i : ObjectId) : Step S :=
  fun x w t => ∃ m u v b answers,
    TemporalText.Call strict r p.good i (input x) w m u t v b answers

def Failing (strict : Bool) (r : Realm) (p : Program) (i : ObjectId) : Step S :=
  fun x w t => TemporalInvalid.Assertions strict r p.action.site i x w p.attempts t

structure Checked (helpers : Bool) (p : Program) : Prop where
  helper : p.expected.usesHelper = helpers
  listed : p.action.site.target.Listed
  goal : p.action.site.goal.isSome = true
  permit : TemporalText.Allowed p.good
  prepared : TemporalInvalid.prepared p.action.site p.binding = true
  limit : p.normal.length ≤ Arrays.maxLength
  ne : p.normal.isEmpty = false
  successes : p.normal.all (fun x => TemporalText.trial p.good (input x)) = true
  order : p.binding.isNone = true ∨ p.late.isNone = true
  second : TemporalInvalid.prepared p.action.site p.bound = true
  limit' : p.exceptional.length ≤ Arrays.maxLength
  ne' : p.exceptional.isEmpty = false
  nonempty : p.attempts.isEmpty = false
  calls : p.attempts.all (TemporalInvalid.Attempt.admitted p.action.site p.bound) = true
  errors : p.exceptional.all (TemporalInvalid.fails p.action.site) = true

theorem checked (h : check helpers p = true) : Checked helpers p := by
  simp only [check,TemporalText.check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨left,order⟩,second⟩,limit'⟩,ne'⟩,nonempty⟩,calls⟩,errors⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨use,listed⟩,goal⟩,align⟩,uses⟩,prep⟩,call⟩,limit⟩,ne⟩,ok⟩ := left
  change (p.normal.map input).length ≤ _ at limit
  change (p.normal.map input).isEmpty = false at ne
  change (p.normal.map input).all (TemporalText.trial p.good) = true at ok
  rw [List.length_map] at limit
  rw [List.isEmpty_map] at ne
  rw [List.all_map] at ok
  exact ⟨use,TemporalBuiltin.listed listed,goal,⟨align,uses,call⟩,prep,limit,ne,ok,order,
    second,limit',ne',nonempty,calls,errors⟩

theorem early (strict : Bool) (pre : Live r p.action.site w) (h : Checked helpers p)
    (stored : TemporalText.Stored r w p.good i)
    (ready : Available w a p.normal.length 0 p.normal) :
    ∃ t, Walk (Successful strict r p i) a p.normal.length w 0 p.normal t ∧ w.extendsHeap t := by
  refine walk _ _ ready ?_ h.successes
  intro x u pres ok
  obtain ⟨m,v,t,value,b,out,one,kept⟩ := TemporalText.call strict (pre.preserved pres)
    (stored.preserved pres) h.permit ok
  exact ⟨_,⟨_,_,_,_,_,one⟩,kept⟩

inductive Between (r : Realm) (p : Program) (i : ObjectId) (w : World S) :
    ObjectId → World S → Prop where
  | keep : p.late = none → Between r p i w i w
  | bind {b j t} : p.binding = none → p.late = some b →
      TemporalInvalid.New r w b.input j t → Between r p i w j t

theorem between (h : Checked helpers p) (s : TemporalText.Stored r w p.good i) :
    ∃ j t, Between r p i w j t ∧ Shared r t p.action.site p.bound j ∧ w.extendsHeap t := by
  cases next : p.late with
  | none =>
    have eq : p.bound = p.binding := by
      rw [Program.bound,next]
      cases p.binding <;> rfl
    refine ⟨_,_,.keep next,?_,World.unchanged _⟩
    rw [eq]; exact s.ready
  | some b =>
    have order := h.order
    rw [next] at order
    have free : p.binding = none := Option.isNone_iff_eq_none.mp
      (order.resolve_right (by intro eq; cases eq))
    obtain ⟨j,t,built,shared,pres⟩ := TemporalInvalid.setup r w h.second
    rw [Program.bound,free,next] at built
    cases built with
    | bind made => exact ⟨_,_,.bind free next made,shared,pres⟩

theorem late (strict : Bool) (pre : Live r p.action.site w) (h : Checked helpers p)
    (shared : Shared r w p.action.site p.bound i)
    (ready : Available w a p.exceptional.length 0 p.exceptional) :
    ∃ t, Walk (Failing strict r p i) a p.exceptional.length w 0 p.exceptional t ∧
      w.extendsHeap t := by
  refine walk _ _ ready ?_ h.errors
  intro x u pres bad
  exact TemporalInvalid.assertions strict h.goal (pre.preserved pres)
    (shared.preserved pres) (TemporalInvalid.denied bad) h.calls

end JsProof.Test262.TemporalOffset
