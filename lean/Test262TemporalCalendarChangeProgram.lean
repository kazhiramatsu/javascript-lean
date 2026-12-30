import Test262TemporalCalendarChangeResult

/-!
The top-level declaration list depends on whether the Script uses the
field helper or checks both forms of the missing argument.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarChange
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready)
open TemporalTypes (TypeErrorInfo)
open TemporalPartial (Home)
open Objects.Temporal.CalendarChange (Decision Resolve receives carries convert)
open TemporalRelations (Definition Source)
variable {S : Type} {base w t u v : World S} {r : Realm} {f g : Family} {e : TypeErrorInfo}
  {i j a : ObjectId} {strict : Bool}

open TemporalDay (Declare Initialized)
open TemporalPartial.Initial (realm err world)

structure Program where
  family : Family
  receiver : Definition
  expected : Option Expected
  deriving Lean.ToExpr

def check (p : Program) :=
  receives p.family && TemporalPartial.usable p.family p.receiver.init &&
    TemporalDay.unique (key p.receiver.name :: extra p.expected) &&
    test p.family p.receiver.init p.expected

structure Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo)
    (p : Program) (global : Object) (w t : World S) : Prop where
  scope : ∃ a b i u, Declare (.script strict) ⟨global,[]⟩
      (key p.receiver.name :: extra p.expected) a ∧
    TemporalPartial.Constructed strict r w p.family p.receiver.init i u ∧
    Initialized (.script strict) a (key p.receiver.name) (.object i) b ∧
    b.read (.script strict) (key p.receiver.name) = some (.object i) ∧ b.target = global ∧
    Finish strict r e p.family i b u p.expected t ∧ Ready r t p.family i
  frame : w.extendsHeap t

variable {p : Program}

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r : Realm} {e : TypeErrorInfo} {w : World S} (global : Object),
    Live r e p.family w → ∃ t, Executed strict r e p global w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨family,src⟩,uniq⟩,checks⟩ := ok
  intro S r e w global h
  obtain ⟨a,decl,pending,_,old⟩ := TemporalDay.declare (e := ⟨global,[]⟩)
    (.script strict) uniq (fun _ _ => rfl)
  obtain ⟨i,u,made,wu⟩ := TemporalPartial.construct strict h.host src
  obtain ⟨b,init,rest⟩ := pending.start (.script strict) (.object i)
  obtain ⟨t,done,ext⟩ := finish strict (h.more wu) made family rest checks
  exact ⟨_,⟨a,b,i,u,decl,made,init,(init.now.read _).1,init.target.trans old,done,
    made.ready.preserved ext⟩,World.append wu ext⟩

theorem realized (ok : check p = true) (v : Verified strict p) :
    ∃ t, Executed strict (realm p.family) err p {} world t := by
  simp only [check,Bool.and_eq_true] at ok
  exact v _ (initial _ ok.1.1.1)

end JsProof.Test262.TemporalCalendarChange
