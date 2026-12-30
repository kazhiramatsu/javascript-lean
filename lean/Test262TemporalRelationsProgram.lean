import Test262TemporalRelationsAssert

/-!
Every row runs on the post-state of its predecessor and keeps all
lexical bindings live. Supply both a universal statement under the
realm assumptions and an execution with concrete intrinsic objects.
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

inductive RanAll (strict : Bool) (r : Realm) (s : Signature) (e : Env) :
    List Query → Memory S → Memory S → Prop
  | done {m : Memory S} : RanAll strict r s e [] m m
  | cons {q : Query} {qs : List Query} {m l n : Memory S} :
      Ran strict r s e q m l → RanAll strict r s e qs l n → RanAll strict r s e (q::qs) m n

theorem runAll {qs : List Query} (strict : Bool) (live : Home r s m.state)
    (allowed : s.family ≠ .duration) (env : Present r s.family writable ds e m)
    (ok : qs.all (Query.valid s ds) = true) :
    ∃ n, RanAll strict r s e qs m n ∧ Ext m n := by
  induction qs generalizing m with
  | nil => exact ⟨m,.done,Ext.refl _⟩
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨l,one,ml⟩ := run strict live allowed env ok.1
    obtain ⟨n,more,ln⟩ := ih (live.more ml.heap) (env.more ml) ok.2
    exact ⟨n,.cons one more,ml.next ln⟩

structure Executed (strict : Bool) (r : Realm) (p : Program) (global : Object)
    (m n : Memory S) : Prop where
  listed : p.sig.site.target.Listed
  active : !p.tests.isEmpty = true
  decls : ∃ e h l, Declare (.script strict) p.mutableNames ⟨global,[]⟩ (names p.definitions) e ∧
    Setup strict r p.sig.family p.mutableNames p.definitions e m h l ∧ h.target = global ∧
    RanAll strict r p.sig h p.tests l n ∧
    Present r p.sig.family p.mutableNames p.definitions h n
  frame : Ext m n

variable {p : Program}

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r : Realm} {m : Memory S} (global : Object),
    Home r p.sig m.state → ∃ n, Executed strict r p global m n

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨allowed,kind⟩,unique⟩,start⟩,nonempty⟩,all⟩ := ok
  intro S r m global live
  obtain ⟨e,declared,pending,_,target⟩ := declare (e := ⟨global,[]⟩) (.script strict)
    p.mutableNames unique (fun _ _ => rfl)
  obtain ⟨h,l,installed,out⟩ := setup strict live pending start
  obtain ⟨n,ran,ln⟩ := runAll strict (live.more out.ext.heap) kind out.objects all
  exact ⟨n,TemporalBuiltin.listed allowed,nonempty,⟨e,h,l,declared,installed,out.target.trans target,
    ran,out.objects.more ln⟩,out.ext.next ln⟩

def empty (s : Signature) : Memory Unit := ⟨Initial.world s,fun _ => none⟩

theorem realized (proof : Verified strict p) :
    ∃ n, Executed strict Initial.realm p {} (empty p.sig) n :=
  proof (m := empty p.sig) {} (Initial.possible _)

end JsProof.Test262.TemporalRelations
