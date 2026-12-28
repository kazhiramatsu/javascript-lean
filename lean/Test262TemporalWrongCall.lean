import Test262TemporalWrongProgram

/-!
Keep the conversion argument distinct from an absent argument and from
an explicit undefined options argument. Only a regular call may need
to construct another comparator or the plainTime wrapper.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalWrong
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum Number)
open Like (Target Route)
open IntrinsicOwn (HasSlot)

variable {S : Type} {r : Realm} {w z u : World S} {e : TypeErrorInfo}
  {s : Site} {i j : ObjectId} {t : Target} {k : Part} {route : Route}
variable {ctor getter fn : ObjectId} {p : Program} {g : Group}
  {strict dynamic : Bool} {v x opt : V}

open TemporalInfinity (Along Sequence)

def Resolved (strict : Bool) (r : Realm) (s : Site) (path : Route) (w : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target ∧ r.calls r.fn = true ∧
    TemporalNumeric.route s = some path

def Initial (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program) (w z : World S) :=
  if p.initial then
    Resolved strict r p.site p.path w ∧ p.site.op = .fromString ∧
      Like.Rejected p.path .undef w.heap ∧ TemporalTypes.Caught r e w z .type
  else w = z

theorem initial (strict : Bool) (live : Global r e p.site w) (ok : Checked p) :
    ∃ z, Initial strict r e p w z ∧ w.extendsHeap z := by
  by_cases enabled : p.initial = true
  ·
    obtain ⟨isFrom,rejected⟩ := ok.before enabled
    obtain ⟨z,caught,later⟩ := TemporalTypes.caught live .type
    refine ⟨z,?_,later⟩
    rw [Initial,ite_eq_left enabled]
    exact ⟨⟨live.site.resolved strict,live.site.callable,ok.routeOK⟩,isFrom,
      (Like.rejected_iff _ _ _).mpr rejected,caught⟩
  · refine ⟨w,?_,World.unchanged _⟩
    rw [Initial,ite_eq_right enabled]

def Call (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program) (i : ObjectId)
    (dynamic : Bool) (v : V) (a : Attempt) (w z : World S) :=
  Resolved strict r p.site p.path w ∧ ∃ u, TemporalNumeric.Entry r p.site w i v a u ∧
    Failure u p.path .undef v (expected dynamic v) ∧ TemporalTypes.Caught r e u z (expected dynamic v)

theorem calls (strict : Bool) (live : Global r e p.site w) (ok : Checked p)
    (shared : Shared r w p.site p.binding i) (valid : Group.OK p.site p.binding p.path dynamic g)
    (bad : Stable p.path dynamic w v) :
    ∃ z, Sequence (Call strict r e p i dynamic v) g.attempts w z ∧ w.extendsHeap z := by
  have many : Along (Call strict r e p i dynamic v) g.attempts w := by
    intro a member u wu
    have live' := live.preserved wu
    obtain ⟨y,entered,uy⟩ := TemporalNumeric.entry live'.site (shared.preserved wu)
      (valid.admitted a member) v
    obtain ⟨z,caught,yz⟩ := TemporalTypes.caught (live'.preserved uy) (expected dynamic v)
    exact ⟨z,⟨⟨live'.site.resolved strict,live'.site.callable,ok.routeOK⟩,y,entered,
      bad _ (World.append wu uy) _ (.omitted rfl),caught⟩,World.append uy yz⟩
  exact TemporalInfinity.sequenceAt many 0

def WithOption (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program) (fn : ObjectId)
    (dynamic : Bool) (v opt : V) (w z : World S) :=
  Displayed w fn opt ∧ Resolved strict r p.site p.path w ∧ p.site.op = .fromString ∧
    Failure w p.path opt v (expected dynamic v) ∧ TemporalTypes.Caught r e w z (expected dynamic v)

def OptionalLoop (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program) (fn : ObjectId)
    (dynamic enabled : Bool) (v : V) (w z : World S) :=
  if enabled then
    ∃ xs j u, BuiltOptions r w xs j u ∧
      TemporalTypes.Walk (WithOption strict r e p fn dynamic v) j xs.length u 0 xs z
  else w = z

theorem optionalLoop (strict : Bool) (live : Global r e p.site w) (ok : Checked p)
    (printer : Printable w r fn) (valid : Group.OK p.site p.binding p.path dynamic g)
    (bad : Stable p.path dynamic w v) :
    ∃ z, OptionalLoop strict r e p fn dynamic g.withOptions v w z ∧ w.extendsHeap z := by
  by_cases enabled : g.withOptions = true
  ·
    obtain ⟨xs,j,u,built,avail,wu,future⟩ := options printer
    have many : Along (WithOption strict r e p fn dynamic v) xs u := by
      intro opt mem y uy
      have wy := World.append wu uy
      have here := live.preserved wy
      have slot := future opt mem y uy
      obtain ⟨z,caught,yz⟩ := TemporalTypes.caught here (expected dynamic v)
      exact ⟨z,⟨slot.message,⟨here.site.resolved strict,here.site.callable,ok.routeOK⟩,valid.direct enabled,
        bad _ wy opt slot.overflow,caught⟩,yz⟩
    obtain ⟨z,steps,uz⟩ := walk many avail
    refine ⟨z,?_,World.append wu uz⟩
    rw [OptionalLoop,ite_eq_left enabled]
    exact ⟨_,_,_,built,steps⟩
  · refine ⟨w,?_,World.unchanged _⟩
    rw [OptionalLoop,ite_eq_right enabled]

end JsProof.Test262.TemporalWrong
