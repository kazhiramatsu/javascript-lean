import Test262TemporalRelationsMemory
import Test262TemporalRelationsScope

/-!
A lookup in the checked declaration list yields an actual initialized
binding, not only a value. Thread all distinct object identities through
the same environment and prove that each initializer preserves the rest.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelations
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalInvalid (Realm Site Live Ready)
open ISO.Bounds (Stamp zoneNS)
open ZoneString (Zone)
open Relations (fields order zone same)
open TemporalStringSeries (Memory Ext)
open TopLevel (Goal Cell Env)
variable {S : Type} {r : Realm} {s : Signature} {f : Family} {i j k : ObjectId}
  {strict writable : Bool} {m n l u v : Memory S} {a b : Stamp} {x : String}
  {e h : Env} {ds : List Definition} {src : Source} {w t : World S} {q : Query}

def Present (r : Realm) (f : Family) (writable : Bool) (ds : List Definition)
    (e : Env) (m : Memory S) :=
  ∀ x a, lookup f x ds = some a → ∃ i, Bound writable e (key x) i ∧ Stored r f m a i

theorem Present.more (h : Present r f writable ds e m) (ext : Ext m n) :
    Present r f writable ds e n := by
  intro x a ok
  obtain ⟨i,cell,held⟩ := h x a ok
  exact ⟨i,cell,held.more ext⟩

theorem Present.cons {d : Definition} (tail : Present r f writable ds e m)
    (read : d.init.read f = some a) (cell : Bound writable e (key d.name) i)
    (obj : Stored r f m a i) : Present r f writable (d::ds) e m := by
  intro name value hit
  rw [lookup] at hit
  split at hit
  · rename_i eq
    rw [read] at hit
    cases hit
    exact ⟨i,eq ▸ cell,obj⟩
  · exact tail _ _ hit

inductive Setup (strict : Bool) (r : Realm) (f : Family) (writable : Bool) :
    List Definition → Env → Memory S → Env → Memory S → Prop
  | done {e : Env} {m : Memory S} : Setup strict r f writable [] e m e m
  | cons {d : Definition} {ds : List Definition} {e h u : Env} {m n l : Memory S}
      {a : Stamp} {i : ObjectId} : CreatedFrom strict r f d.init m a i l →
      Initialized (.script strict) writable e (key d.name) i h →
      Setup strict r f writable ds h l u n → Setup strict r f writable (d::ds) e m u n

structure Installed (r : Realm) (f : Family) (writable : Bool) (ds : List Definition)
    (e : Env) (m : Memory S) (h : Env) (n : Memory S) : Prop where
  objects : Present r f writable ds h n
  kept : ∀ {x i}, Bound writable e x i → Bound writable h x i
  target : h.target = e.target
  ext : Ext m n

theorem setup (strict : Bool) (live : Home r s m.state) (pending : Pending writable e (names ds))
    (ok : ds.all (fun d => (d.init.read s.family).isSome) = true) :
    ∃ h n, Setup strict r s.family writable ds e m h n ∧ Installed r s.family writable ds e m h n := by
  induction ds generalizing e m with
  | nil => exact ⟨e,m,.done,⟨fun _ _ h => (by cases h),fun b => b,rfl,Ext.refl _⟩⟩
  | cons d ds ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases read : d.init.read s.family with
    | none => rw [read] at ok; cases ok.1
    | some a =>
      obtain ⟨i,l,built,ml⟩ := create strict live read
      obtain ⟨g,init,wait⟩ := Pending.start (.script strict) (k := key d.name) (ks := names ds) pending i
      obtain ⟨h,n,rest,out⟩ := ih (live.more ml.heap) wait ok.2
      refine ⟨h,n,.cons built init rest,⟨?_,fun b => out.kept (init.keeps b),
        out.target.trans init.target,ml.next out.ext⟩⟩
      exact out.objects.cons read (out.kept init.now) (built.allocated.slots.more out.ext)

end JsProof.Test262.TemporalRelations
