import Test262TemporalCalendarObjectIteration

/-!
Array.prototype.forEach captures the bound once. The dense own data
property read at each step witnesses both presence and the exact
identity delivered to the callback.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarObject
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
open TemporalPartialAccess (EligibleList Eligible Outside Configured Dense values)
open TemporalCalendarChange (Live Copy Resolved)
open TemporalPartial (Constructed)
open TemporalDay (bound Initialized Pending)
open TopLevel (Env)
variable {ids : List ObjectId} {k n : Nat}

inductive Visit (strict : Bool) (r : Realm) (f : Family) (src : Source) (a n : Nat) :
    World S → Nat → List ObjectId → World S → Prop
  | done {w : World S} : Visit strict r f src a n w n [] w
  | more {w u t : World S} {j pos : Nat} {rest : List ObjectId} :
      pos < n → TemporalPartial.Index w a pos (.object j) →
      Iteration strict r f src w j u →
      Visit strict r f src a n u (pos+1) rest t →
      Visit strict r f src a n w pos (j::rest) t

theorem visit (strict : Bool) (h : Live r e f base) (ok : receives f = true)
    {src : Source} (valid : TemporalPartial.usable f src = true)
    (bw : base.extendsHeap w) (items : Inputs r base w ids) (dense : Dense w a n k ids) :
    ∃ t, Visit strict r f src a n w k ids t ∧ base.extendsHeap t := by
  induction ids generalizing k w with
  | nil =>
    have done : k = n := dense.1
    subst k
    exact ⟨_,.done,bw⟩
  | cons j ids ih =>
    obtain ⟨u,first,frame,bu⟩ := iteration strict h ok valid bw items
    have lt : k < n := by rw [← dense.1]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    obtain ⟨t,tail,bt⟩ := ih bu (items.tail frame) (dense.next frame (World.unchanged _))
    exact ⟨_,.more lt dense.head first tail,bt⟩

structure Program where
  decls : List Entry
  family : Family
  receiver : Source
  deriving Lean.ToExpr

def check (p : Program) :=
  receives p.family && TemporalPartial.usable p.family p.receiver &&
    TemporalDay.unique (keys p.decls) && p.decls.all Entry.test &&
    !p.decls.isEmpty && decide (p.decls.length ≤ Arrays.maxLength)

structure Executed (strict : Bool) (r : Realm) (p : Program) (global : Object)
    (w t : World S) : Prop where
  scope : ∃ a b ids arr u v, TemporalDay.Declare (.script strict) ⟨global,[]⟩ (keys p.decls) a ∧
    Create strict r a w p.decls ids b u ∧ b.target = global ∧
    TemporalTypes.Literal r u (values ids) arr v ∧ TemporalPartial.Size v arr p.decls.length ∧
    Visit strict r p.family p.receiver arr p.decls.length v 0 ids t
  active : (!p.decls.isEmpty) = true
  frame : w.extendsHeap t

variable {p : Program}

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r : Realm} {e : TypeErrorInfo} {w : World S} (global : Object),
    Live r e p.family w → ∃ t, Executed strict r p global w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨fam,src⟩,uniq⟩,good⟩,active⟩,limit⟩ := ok
  intro S r e w global h
  obtain ⟨a,decl,pending,_,old⟩ := TemporalDay.declare (e := ⟨global,[]⟩)
    (.script strict) uniq (fun _ _ => rfl)
  obtain ⟨ids,b,u,built,_,same,len,items,wu⟩ := create strict h.host pending good
  obtain ⟨arr,v,literal,dense,uv⟩ := TemporalPartialAccess.store r u items.1 (len ▸ limit)
  obtain ⟨t,seen,wt⟩ := visit strict h fam src (World.append wu uv) (items.more uv) dense
  have length := dense.length
  rw [← len] at length seen
  exact ⟨_,⟨a,b,ids,arr,u,v,decl,built,same.trans old,literal,length,seen⟩,active,wt⟩

open TemporalPartial.Initial in
theorem realized (ok : check p = true) (v : Verified strict p) :
    ∃ t, Executed strict (realm p.family) p {} world t := by
  simp only [check,Bool.and_eq_true] at ok
  exact v _ (TemporalCalendarChange.initial _ ok.1.1.1.1.1)

end JsProof.Test262.TemporalCalendarObject
