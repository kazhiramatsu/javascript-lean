import Test262TemporalInstantInputEffect

/-!
Instantiate all lexical constants at Script entry. Each successful read or verified throw advances the same world. The concrete witness supplies the namespace, the two inherited accessors and three disjoint exception constructors.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInstantInput
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key)
open TemporalBuiltin (ValueSlot Resolved resolved)
open IntrinsicOwn (HasSlot Reads)
open TemporalAccessor (Obtained)
open TopLevel (Env)
open TopLevel.Constants (Declared Pending)
open TemporalAccessor (Bind)
variable {S : Type} {r : Realm} {w t : World S} {e g : Env}

inductive Runs (strict : Bool) (r : Realm) :
    Program → World S → Env → World S → Env → Prop where
  | nil {w : World S} {e} : Runs strict r [] w e w e
  | cons {w t z : World S} {e g f : Env} {a : Row} {rs : Program} :
      Lookup strict r w a.entry → Checked a → Effect strict r w e a.expect t g →
      Runs strict r rs t g z f → Runs strict r (a::rs) w e z f

theorem runs {p : Program} (strict : Bool) (live : Live r w)
    (pending : Pending e (names p)) (distinct : (names p).Nodup) (all : p.all Row.ok = true) :
    ∃ z f, Runs strict r p w e z f ∧ w.extendsHeap z ∧ f.target = e.target := by
  induction p generalizing w e with
  | nil => exact ⟨w,e,.nil,w.unchanged,rfl⟩
  | cons a rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    have ok := checked all.1
    obtain ⟨t,g,done,ext,rest,tail,global⟩ := effect strict live ok pending distinct
    obtain ⟨z,f,more,grown,last⟩ := ih (live.later ext) rest tail all.2
    exact ⟨z,f,.cons (lookup strict live _) ok done more,World.append ext grown,last.trans global⟩

def Executed (strict : Bool) (p : Program) (r : Realm) (global : Object)
    (w z : World S) :=
  ∃ e f, Declared strict (names p) ⟨global,[]⟩ e ∧
    Pending e (names p) ∧ Runs strict r p w e z f ∧
    w.extendsHeap z ∧ f.target = global

def Verified (strict : Bool) (p : Program) :=
  ∀ (S : Type) (r : Realm) (global : Object) (w : World S),
    Live r w → ∃ z, Executed strict p r global w z

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  intro S r global w live
  obtain ⟨e,decl,target,pending,_⟩ := TopLevel.Constants.prepare
    (e := ⟨global,[]⟩) strict ok.1 (fun _ _ => rfl)
  obtain ⟨z,f,run,pres,keeps⟩ := runs strict live pending ok.1 ok.2
  exact ⟨z,e,f,decl,pending,run,pres,keeps.trans target⟩

theorem realized {p : Program} {strict : Bool} (h : Verified strict p) :
    ∃ z, Executed strict p Example.realm {} Example.world z :=
  h Unit _ {} _ Example.live

end JsProof.Test262.TemporalInstantInput
