import Test262TemporalPartialAccessWalk

/-!
Top-level lexical declarations, the array literal, and every iteration share one world.
The execution theorem quantifies over every admissible UTC clock.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPartialAccess
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo)
open TemporalPartial (Home)
open Objects.Temporal.Partial (excluded)
variable {S : Type} {base w t u v : World S} {r : Realm} {f : Family} {e : TypeErrorInfo}
  {i j a : ObjectId} {strict : Bool}

open TemporalRelations (Definition Declare Initialized)
open TemporalPartial (site Constructed)
open TemporalPartial.Initial (realm err world)

structure Program where
  receiver : Definition
  source : String
  rows : List Source
  deriving Lean.ToExpr

def check (p : Program) :=
  (site .dateTime).target.admitted && TemporalPartial.usable .dateTime p.receiver.init &&
    TemporalDay.unique [key p.receiver.name,key p.source] && !p.rows.isEmpty &&
    decide (p.rows.length ≤ Arrays.maxLength) && p.rows.all Source.allowed

structure Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (clock : Clock)
    (p : Program) (global : Object) (w t : World S) : Prop where
  listed : (site .dateTime).target.Listed
  active : (!p.rows.isEmpty) = true
  execution : ∃ a b c i j u v z ids, Declare (.script strict) false ⟨global,[]⟩
      [key p.receiver.name,key p.source] a ∧
    Constructed strict r w .dateTime p.receiver.init i u ∧
    Initialized (.script strict) false a (key p.receiver.name) i b ∧
    Gather strict r clock 0 u p.rows ids v ∧
    TemporalTypes.Literal r v (values ids) j z ∧
    Initialized (.script strict) false b (key p.source) j c ∧
    c.target = global ∧
    c.read (.script strict) (key p.receiver.name) = some (.object i) ∧
    c.read (.script strict) (key p.source) = some (.object j) ∧
    TemporalTypes.Walk (Body strict r e i) j p.rows.length z 0 (values ids) t ∧
    Ready r t .dateTime i
  frame : w.extendsHeap t

variable {p : Program}

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r : Realm} {e : TypeErrorInfo} {w : World S} (global : Object) (clock : Clock),
    Live r e w → ∃ t, Executed strict r e clock p global w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨listed,src⟩,uniq⟩,active⟩,limit⟩,usable⟩ := ok
  intro S r e w global clock h
  obtain ⟨a,decl,pending,_,old⟩ := TemporalRelations.declare (e := ⟨global,[]⟩)
    (.script strict) false uniq (fun _ _ => rfl)
  obtain ⟨i,u,made,wu⟩ := TemporalPartial.construct strict h.host src
  obtain ⟨b,init,rest⟩ := pending.start (.script strict) i
  obtain ⟨ids,v,steps,size,items,uv⟩ := gather strict (h.more wu) clock 0 usable
  obtain ⟨j,z,stored,array,vz⟩ := store r v items (size.symm ▸ limit)
  obtain ⟨c,bind,_⟩ := rest.start (.script strict) j
  obtain ⟨t,seen,ut⟩ := walk strict (h.host.more wu) made.ready
    (World.append uv vz) (items.more vz) array
  rw [size] at seen
  exact ⟨t,TemporalBuiltin.listed listed,active,
    ⟨a,b,c,i,j,u,v,z,ids,decl,made,init,steps,stored,bind,
      bind.target.trans (init.target.trans old),(bind.keeps init.now).read _,bind.now.read _,
      seen,made.ready.preserved ut⟩,World.append wu ut⟩

theorem realized (v : Verified strict p) :
    ∃ t, Executed strict (realm .dateTime) err (fun _ => Now.epoch) p {} world t :=
  v _ _ initial

end JsProof.Test262.TemporalPartialAccess
