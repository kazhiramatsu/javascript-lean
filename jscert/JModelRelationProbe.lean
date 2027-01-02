import JModelRelationBinary
import FlowLinearGuard

/-!
The assertion checks two expressions in the same store. The catch
path accepts only an abrupt comparison and installs the thrown value
or freshly allocated TypeError before inspecting the catch clause.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.OperandOrder
open Test262 Test262.RelationOrder Objects
open Flow.Linear (Code machine insist insisting fetch fetching)
open Flow.ObjectEffect (next lift atomic chain)
open Flow.Effect (Implements)
variable {h s t u : RelationOrder.Store} {strict : Bool}
  {b : Binary} {l r v : RelationOrder.V} {a : Bool} {e : Caught}
  {p : RelationOrder.Program} {src : String}

open Flow.Linear (require require_iff)
abbrev Step := Code RelationOrder.Store Unit

def normal {A : Type} (expr : Expr A) (k : A → Step) : Step :=
  expr.bind fun
    | .normal x => k x
    | _ => .blocked "Expected a normal value."

theorem normal_iff {A : Type} {expr : Expr A} {k : A → Step} :
    Flow.Runs machine (normal expr k) h () t ↔
    ∃ x s, Flow.Runs machine expr h (.normal x) s ∧ Flow.Runs machine (k x) s () t := by
  rw [normal,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨out,s,op,rest⟩
    cases out with
    | normal x => exact ⟨x,s,op,rest⟩
    | _ => cases rest
  · rintro ⟨x,s,op,rest⟩
    exact ⟨.normal x,s,op,rest⟩

def expect (b : Binary) (a : Bool) : Step :=
  normal (compare b) fun v => require (v = a) (.done ())

theorem expect_iff :
    Flow.Runs machine (expect b a) h () t ↔ Evaluated h b (.normal a,t) := by
  rw [expect,normal_iff]
  constructor
  · rintro ⟨_,_,ran,ok⟩
    obtain ⟨rfl,endRun⟩ := require_iff.mp ok
    obtain ⟨_,rfl⟩ := Flow.Runs.done_iff.mp endRun
    exact compared.mp ran
  · intro ran
    exact ⟨a,t,compared.mpr ran,require_iff.mpr ⟨rfl,.done⟩⟩

def agree (x y : Binary) : Step := normal (compare x) (expect y)

theorem agree_iff {x y : Binary} :
    Flow.Runs machine (agree x y) h () t ↔ Agree h x y t := by
  rw [agree,normal_iff,Agree]
  exact exists_congr fun _ => exists_congr fun _ => and_congr compared expect_iff

def install (f : RelationOrder.Store → Option RelationOrder.Store) : Step :=
  .read fun s => fetch (f s) fun t => .write t (.done ())

theorem install_iff {f : RelationOrder.Store → Option RelationOrder.Store} :
    Flow.Runs machine (install f) h () t ↔ f h = some t := by
  rw [install,Flow.Runs.read_iff,fetching]
  constructor
  · rintro ⟨_,ok,rest⟩
    obtain ⟨_,rfl⟩ := Flow.Runs.done_iff.mp (Flow.Runs.write_iff.mp rest)
    exact ok
  · intro ok; exact ⟨t,ok,.write .done⟩

def attempt (b : Binary) (e : Caught) : Step :=
  (compare b).bind fun result =>
    (Flow.Plan.action (fun s => catchValue (result,s)) "Expected an exception.").bind fun v =>
      install fun t => handler v t e

theorem caught :
    Flow.Runs machine (attempt b e) h () t ↔ Attempted h b e t := by
  rw [attempt,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨out,_,ran,nextStep⟩
    obtain ⟨v,s,got,rest⟩ := Flow.Runs.bind_iff.mp nextStep
    exact ⟨_,v,s,compared.mp ran,Flow.Runs.action_iff.mp got,install_iff.mp rest⟩
  · rintro ⟨⟨out,mid⟩,v,s,ran,got,rest⟩
    exact ⟨out,mid,compared.mpr ran,.bind (Flow.Runs.action_iff.mpr got) ((install_iff (f := fun q => handler v q e)).mpr rest)⟩

end JsProof.JSCert.Registered.OperandOrder
