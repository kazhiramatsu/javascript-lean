import Test262TemporalValueOfFrame

/-!
Evaluate the initializers in source order. Resolve the constructor
or static from in the same realm on each step. Each constant receives
a fresh reference after its source conversion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalValueOf
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalInvalid (Realm Ready)
open TemporalLex (Reader take word string endTest arrow)

variable {S : Type} {r : Realm} {e : Extra} {f : Family} {w t u : World S}
  {ns ks : Names} {env env' : Env} {i : ObjectId} {p : Program} {strict : Bool}

def Located (strict : Bool) (r : Realm) (w : World S) (f : Family) : Source → Prop
  | .newObject _ => TemporalBuiltin.Resolved strict w.heap r.root r.ctor (.ctor f.name)
  | .fromText .. => TemporalBuiltin.Resolved strict w.heap r.root r.fn (site f).target

theorem locate (strict : Bool) (h : Live r e f w) (src : Source) : Located strict r w f src := by
  cases src with
  | newObject _ => exact TemporalBuiltin.resolved strict (.ctor h.global.site.first)
  | fromText _ _ => exact h.global.site.resolved strict

inductive Initialized (strict : Bool) (r : Realm) (f : Family) :
    World S → Env → List Binding → World S → Env → Prop where
  | nil {w : World S} {env : Env} : Initialized strict r f w env [] w env
  | cons {b : Binding} {bs v} {i : ObjectId} {w t u : World S} {env env' : Env} :
      b.src.owner = f → Located strict r w f b.src → Converted b.src v → v.family = f →
      w.create r.prototype v = some (i,t) → w.Created r.prototype v i t →
      TemporalBuiltin.Bound strict b.name i →
      Initialized strict r f t (bind env b.name i) bs u env' →
      Initialized strict r f w env (b::bs) u env'

theorem initialized (strict : Bool) (live : Live r e f w)
    (locals : Frame r f ns env w) {bs : List Binding} (ok : prepare f ns bs = some ks) :
    ∃ u env', Initialized strict r f w env bs u env' ∧ Frame r f ks env' u ∧ w.extendsHeap u := by
  induction bs generalizing w env ns with
  | nil =>
    cases ok
    exact ⟨_,_,.nil,locals,World.unchanged _⟩
  | cons b bs ih =>
    rw [prepare] at ok
    split at ok
    case isFalse => cases ok
    rename_i accepted
    unfold accepts at accepted
    obtain ⟨names,success⟩ := Bool.and_eq_true_iff.mp accepted
    obtain ⟨absent,owner⟩ := of_decide_eq_true names
    have free : b.name ∉ ns := by
      intro mem
      rw [named_iff.mpr mem] at absent
      cases absent
    cases read : b.src.read with
    | none => rw [read] at success; cases success
    | some v =>
      rw [read] at success
      obtain ⟨family,valid⟩ := of_decide_eq_true success
      obtain ⟨i,t,made,fresh⟩ := World.created w r.prototype valid
      have ext := fresh.2.2.2.2.2.2
      obtain ⟨u,env',rest,frame,final⟩ :=
        ih (live.keep ext) (locals.append free family fresh) ok
      exact ⟨u,env',.cons owner (locate _ live _) (Source.converted read) family made fresh
        (TemporalBuiltin.bound _ _ _) rest,frame,World.append ext final⟩

end JsProof.Test262.TemporalValueOf
