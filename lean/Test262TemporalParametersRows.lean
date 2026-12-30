import Test262TemporalParametersFields

/-!
Thread the state of each call into the next declaration or helper
invocation. Fresh objects keep all earlier slots and the optional
source array available for later argument evaluation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalParameters
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalHelpers (Helper)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalNewRequired (Home)
open TemporalRelations (Pending)
open TopLevel (Goal Env)

variable {S : Type} {w u : World S} {e b : Env} {s : Seed} {g : Goal} {h : Helper}
  {r : Realm} {err : TypeErrorInfo} {strict : Bool} {v : Payload} {i : ObjectId} {x : Row}

theorem keep {f : Family} (live : Home r err f w) (ext : w.extendsHeap u) :
    Home r err f u := ⟨live.1.preserved ext,live.2⟩

structure Ran (strict : Bool) (r : Realm) (h : Helper) (s : Seed) (x : Row)
    (e : Env) (w : World S) (b : Env) (u : World S) : Prop where
  performed : ∃ i v, Constructed strict r s h x e w i v u ∧
    Receive (.script strict) e i x.binding b ∧ Inspected strict s h x b u i v
  prior : Keeps e b
  global : b.target = e.target
  frame : w.extendsHeap u

theorem run {ks} (strict : Bool) (live : Home r err h.family w)
    (pending : Pending false e (x.keys ++ ks)) (ready : Ready e w s)
    (ok : rowOK h s x = true) :
    ∃ b u, Ran strict r h s x e w b u ∧ Pending false b ks := by
  unfold rowOK at ok
  obtain ⟨⟨args,fields⟩,ok⟩ := (Bool.and_eq_true_iff.mp ok).imp_left Bool.and_eq_true_iff.mp
  cases hit : (constructor h s x).evaluate with
  | none => rw [hit] at ok; cases ok
  | some v =>
    rw [hit] at ok
    obtain ⟨i,u,made,ext⟩ := construct strict live ready (legal args) hit
    obtain ⟨b,got,rest,prior,target⟩ := receive (ks := ks) (name := x.binding)
      (.script strict) i pending
    have checked := inspected (x := x) (h := h) strict made.created.2.2.2.1
      (ready.later prior ext) (legal fields) ok
    exact ⟨b,u,⟨⟨i,v,made,got,checked⟩,prior,target,ext⟩,rest⟩

inductive RanAll (strict : Bool) (r : Realm) (h : Helper) (s : Seed) :
    Env → World S → List Row → Env → World S → Prop where
  | nil {e : Env} {w : World S} : RanAll strict r h s e w [] e w
  | cons {e b c : Env} {w u t : World S} {x : Row} {xs : List Row} : Ran strict r h s x e w b u →
      RanAll strict r h s b u xs c t → RanAll strict r h s e w (x::xs) c t

theorem runAll {xs} (strict : Bool) (live : Home r err h.family w)
    (pending : Pending false e (keys xs)) (ready : Ready e w s)
    (ok : xs.all (rowOK h s) = true) :
    ∃ b u, RanAll strict r h s e w xs b u ∧ b.target = e.target ∧
      Keeps e b ∧ w.extendsHeap u := by
  induction xs generalizing w e with
  | nil => exact ⟨_,_,.nil,rfl,fun _ _ h => h,World.unchanged _⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨b,u,first,rest⟩ := run (ks := keys xs) strict live pending ready ok.1
    obtain ⟨c,t,tail,target,prior,ext⟩ := ih (keep live first.frame) rest
      (ready.later first.prior first.frame) ok.2
    exact ⟨c,t,.cons first tail,target.trans first.global,fun k v h => prior k v
      (first.prior k v h),World.append first.frame ext⟩

end JsProof.Test262.TemporalParameters
