import Test262TemporalPartialTraversal

/-!
Instantiate the Script declarations before evaluating any initializer.
After all callbacks and catches the receiver binding and its original
internal payload are still live. Supply a concrete realm for the
universal statement over compatible heaps.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPartial
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Clean Part Bag Atom readValue Sample)
open Objects.Temporal.Partial (Getter Property excluded)
open ISO.Bounds (Stamp)
open TemporalRelations (Source Definition Suitable)
variable {S : Type} {w t u : World S} {r : Realm} {f g : Family} {e : TypeErrorInfo}
  {i j : ObjectId} {xs : Bag} {x : V} {strict : Bool}

open TopLevel (Env)
open TemporalRelations (Bound Declare Pending Initialized)

structure Program where
  family : Family
  receiver : Definition
  direct : List Argument
  table : Option Table
  deriving Lean.ToExpr

def names : Option Table → List Key
  | none => []
  | some a => [key a.name]

def check (p : Program) :=
  (site p.family).target.admitted && usable p.family p.receiver.init &&
    TemporalDay.unique (key p.receiver.name :: names p.table) &&
    (!p.direct.isEmpty || p.table.isSome) &&
    p.direct.all (Argument.bad p.family) && p.table.all (Table.ok p.family)

inductive Tail (strict : Bool) (r : Realm) (e : TypeErrorInfo) (f : Family)
    (i : ObjectId) (env : Env) (w : World S) : Option Table → Env → World S → Prop
  | none : Tail strict r e f i env w none env w
  | some {a : Table} {j : ObjectId} {vs : List V} {t u v : World S} {g : Env} :
      Built strict r i a.style a.rows w vs t → TemporalTypes.Literal r t vs j u →
      Initialized (.script strict) false env (key a.name) j g →
      g.read (.script strict) (key a.name) = some (.object j) →
      (a.style = .forEach → Size u j vs.length) →
      Visit strict r e f i a.style j vs.length 0 a.rows vs u v →
      Tail strict r e f i env w (.some a) g v

theorem tail (strict : Bool) (h : Home r e f w) (obj : Ready r w f i)
    {a : Option Table} {env : Env} {id : Key}
    (bound : Bound false env id i) (pending : Pending false env (names a))
    (ok : a.all (Table.ok f) = true) :
    ∃ g t, Tail strict r e f i env w a g t ∧ Bound false g id i ∧
      g.target = env.target ∧ w.extendsHeap t := by
  cases a with
  | none => exact ⟨_,_,.none,bound,rfl,World.unchanged _⟩
  | some a =>
    change Table.ok f a = true at ok
    rw [Table.ok,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨vs,t,built,items,len,wt⟩ := build strict h obj ok.2
    have small : vs.length ≤ Arrays.maxLength := len.symm ▸ ok.1.2
    obtain ⟨j,u,arr,av,tu⟩ := TemporalTypes.literal r t small
    have wu := World.append wt tu
    obtain ⟨g,init,_⟩ := TemporalRelations.Pending.start (.script strict)
      (k := key a.name) (ks := []) pending j
    obtain ⟨v,seen,uv⟩ := visit strict (h.more wu) (obj.preserved wu) (items.more tu) av
    exact ⟨_,_,.some built arr init (init.now.read _) (fun _ =>
      (av.2 _ (World.unchanged _)).1) seen,init.keeps bound,init.target,World.append wu uv⟩

structure Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo)
    (p : Program) (global : Object) (w t : World S) : Prop where
  listed : (site p.family).target.Listed
  active : (!p.direct.isEmpty || p.table.isSome) = true
  execution : ∃ a b c i u v, Declare (.script strict) false ⟨global,[]⟩
      (key p.receiver.name :: names p.table) a ∧
    Constructed strict r w p.family p.receiver.init i u ∧
    Initialized (.script strict) false a (key p.receiver.name) i b ∧
    b.read (.script strict) (key p.receiver.name) = some (.object i) ∧
    Direct strict r e p.family i p.direct u v ∧
    Tail strict r e p.family i b v p.table c t ∧ c.target = global ∧
    c.read (.script strict) (key p.receiver.name) = some (.object i) ∧
    Ready r t p.family i
  frame : w.extendsHeap t

variable {p : Program}

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r : Realm} {e : TypeErrorInfo} {w : World S} (global : Object),
    Home r e p.family w → ∃ t, Executed strict r e p global w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨listed,src⟩,uniq⟩,active⟩,directOK⟩,tableOK⟩ := ok
  intro S r e w global h
  obtain ⟨a,decl,pending,_,old⟩ := TemporalRelations.declare (e := ⟨global,[]⟩)
    (.script strict) false uniq (fun _ _ => rfl)
  obtain ⟨i,u,made,wu⟩ := construct strict h src
  obtain ⟨b,init,rest⟩ := pending.start (.script strict) i
  obtain ⟨v,steps,uv⟩ := direct strict (h.more wu) made.ready directOK
  have wv := World.append wu uv
  obtain ⟨c,t,finish,final,keep,vt⟩ := tail strict (h.more wv)
    (made.ready.preserved uv) init.now rest tableOK
  exact ⟨t,TemporalBuiltin.listed listed,active,⟨a,b,c,i,u,v,decl,made,init,init.now.read _,steps,
    finish,keep.trans (init.target.trans old),final.read _,
    made.ready.preserved (World.append uv vt)⟩,World.append wv vt⟩

theorem realized (ok : check p = true) (v : Verified strict p) :
    ∃ t, Executed strict (Initial.realm p.family) Initial.err p {} Initial.world t := by
  simp only [check,usable,Bool.and_eq_true] at ok
  exact v {} (Initial.live _ ok.1.1.1.1.2.1)

end JsProof.Test262.TemporalPartial
