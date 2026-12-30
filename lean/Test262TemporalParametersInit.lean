import Test262TemporalParametersSpread

/-!
Witness the evaluation and initialization of the optional const
declaration. A constructed object may be passed directly to the
helper or saved and read through a new lexical binding.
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

inductive Prepare (g : Goal) (r : Realm) (e : Env) (w : World S) : Seed → Env → World S → Prop where
  | empty : Prepare g r e w .empty e w
  | scalar {name b} {x : Atom} : Init g e (key name) x.raw b → Prepare g r e w (.scalar name x) b w
  | array {name vs a u b} : TemporalTypes.Literal r w (vs.map Atom.raw) a u →
      Init g e (key name) (.object a) b → Prepare g r e w (.array name vs) b u

structure Prepared (g : Goal) (r : Realm) (s : Seed) (ks : List Key)
    (e : Env) (w : World S) (b : Env) (u : World S) : Prop where
  setup : Prepare g r e w s b u
  pending : Pending false b ks
  inputs : Ready b u s
  global : b.target = e.target
  frame : w.extendsHeap u

theorem prepare {ks} (g : Goal) (r : Realm) (w : World S)
    (names : Pending false e (s.keys ++ ks)) (ok : s.check = true) :
    ∃ b u, Prepared g r s ks e w b u := by
  cases s with
  | empty => exact ⟨_,_,.empty,names,.empty,rfl,World.unchanged _⟩
  | scalar name x =>
    obtain ⟨b,init,rest⟩ := start (ks := ks) (k := key name) g names x.raw
    exact ⟨_,_,.scalar init,rest,.scalar init.get,init.target,World.unchanged _⟩
  | array name vs =>
    have small : (vs.map Atom.raw).length ≤ Arrays.maxLength :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
    obtain ⟨a,u,made,items,ext⟩ := TemporalTypes.literal r w small
    obtain ⟨b,init,rest⟩ := start (ks := ks) (k := key name) g names (.object a)
    exact ⟨_,_,.array made init,rest,.array init.get items,init.target,ext⟩

inductive Receive (g : Goal) (e : Env) (i : ObjectId) : Option String → Env → Prop where
  | direct : Receive g e i none e
  | bound {name b} : Init g e (key name) (.object i) b → b.read g (key name) = some (.object i) →
      Receive g e i (some name) b

theorem receive {name : Option String} {ks : List Key}
    (g : Goal) (i : ObjectId) (names : Pending false e (name.toList.map key ++ ks)) :
    ∃ b, Receive g e i name b ∧ Pending false b ks ∧ Keeps e b ∧ b.target = e.target := by
  cases name with
  | none => exact ⟨_,.direct,names,fun _ _ h => h,rfl⟩
  | some name =>
    obtain ⟨b,init,rest⟩ := start (ks := ks) (k := key name) g names (.object i)
    exact ⟨_,.bound init (read g init.get),rest,init.prior,init.target⟩

end JsProof.Test262.TemporalParameters
