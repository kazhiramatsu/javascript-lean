import Test262TemporalParametersRows

/-!
A successful check entails a nonempty sequence of allocations
from every admitted initial heap. Exhibit a concrete initial realm
to exclude inconsistent assumptions.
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

structure Executed (strict : Bool) (r : Realm) (p : Program) (global : Object)
    (w t : World S) : Prop where
  registered : (TemporalNewRequired.target p.family).Listed
  nonempty : !p.rows.isEmpty = true
  exactSeed : ∀ a, a ∈ p.seed.items → a.input.Exact
  program : ∃ e b c u, TemporalRelations.Declare (.script strict) false ⟨global,[]⟩ p.keys e ∧
    Prepared (.script strict) r p.seed (keys p.rows) e w b u ∧
    RanAll strict r p.helper p.seed b u p.rows c t ∧
    c.target = global ∧ Ready c t p.seed
  frame : w.extendsHeap t

variable {p : Program}

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r : Realm} {err : TypeErrorInfo} {w : World S} (global : Object),
    Home r err p.family w → ∃ t, Executed strict r p global w t

theorem exactItems {xs : List Atom} (ok : xs.all (fun x => x.input.safe) = true) :
    ∀ a, a ∈ xs → a.input.Exact := by
  induction xs with
  | nil => intro a m; cases m
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro a member
    cases member with
    | head => exact Literal.exact_value head
    | tail _ more => exact ih tail _ more

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨registered,fresh⟩,seed⟩,nonempty⟩,all⟩ := ok
  intro S r err w global live
  obtain ⟨e,declared,pending,_,target⟩ := TemporalRelations.declare (e := ⟨global,[]⟩)
    (.script strict) false fresh (fun _ _ => rfl)
  obtain ⟨b,u,setup⟩ := prepare (s := p.seed) (ks := keys p.rows) (.script strict) r w pending seed
  obtain ⟨c,t,ran,keepGlobal,prior,ext⟩ :=
    runAll (h := p.helper) strict (keep live setup.frame) setup.pending setup.inputs all
  refine ⟨t,TemporalBuiltin.listed registered,nonempty,?_,
    ⟨e,b,c,u,declared,setup,ran,keepGlobal.trans (setup.global.trans target),setup.inputs.later prior ext⟩,
    World.append setup.frame ext⟩
  exact exactItems (Bool.and_eq_true_iff.mp seed).2

open TemporalInvalid.Example (realm)
open TemporalNewRequired (world)

theorem realized (ok : Verified strict p) :
    ∃ t, Executed strict realm p {} (world p.family) t :=
  ok {} (TemporalNewRequired.possible _)

end JsProof.Test262.TemporalParameters
