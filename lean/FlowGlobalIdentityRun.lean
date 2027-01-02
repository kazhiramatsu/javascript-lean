import FlowGlobalIdentityRestore
import FlowGlobalIdentityCall
import FlowGlobalIdentityVisible

/-!
Each program starts on its own projection. Handler, intrinsic
address and realm map stay universally quantified. The resulting
completion value is arbitrary in the equivalence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalIdentityComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Heap Object Key ObjectId Calls)
open Values (Text)
open Constants (Identity Addresses)
open GlobalVisibility (Store ObjectAt varKey ascii)
open GlobalVisibilityComposition (Hook define define_eq)
open GlobalIdentity (V Own Wrote Restored setup Intrinsic Form Same Visible standardIds variableKey)
open GlobalPrimitive (num)
open FunctionNewComposition (read read_iff put put_iff)
variable {S : Type} {w u : Heap S} {k q : Key} {v old : V} {i : ObjectId} {rhs : V}
  {strict onlyStrict : Bool} {call : Hook} {h t : Store} {p : Script}
  {out : Objects.Completion V} {keys : List Text} {slot : Identity → ObjectId}

def normal (body : Code Store V) : Action (Option Text) :=
  body.bind fun v => .done (.normal v)

theorem normal_iff {body : Code Store V} :
    Trace (normal body) h (.normal v) t ↔ Trace body h v t := by
  rw [normal,bind_iff]
  constructor
  · rintro ⟨_,_,ran,last⟩
    obtain ⟨eq,rfl⟩ := done_iff.mp last
    cases eq
    exact ran
  · intro ran;exact ⟨_,_,ran,done_iff.mpr ⟨rfl,rfl⟩⟩

def initial (id : ObjectId) : Script → Store
  | .save which _ => setup which id
  | .readonly x _ => GlobalPrimitive.root x
  | .alias _ => GlobalIdentity.unbound
  | .compare _ => ObjectAt {}

def run (call : Hook) (slot : Identity → ObjectId) (strict : Bool) :
    Script → Action (Option Text)
  | .save which n => save call strict which (num n)
  | .readonly x n => normal (readonly call strict x (num n))
  | .alias form => normal (alias call strict form)
  | .compare keys => normal (visible call strict (standardIds slot) keys)

def Executed (strict : Bool) (p : Script) (v : V) :=
  ∀ call slot id, ∃ t, Trace (run call slot strict p) (initial id p) (.normal v) t

def noHooks : Hook := fun _ _ _ h => (.typeError,h)

theorem run_iff :
    Executed strict p v ↔ GlobalIdentity.Executed strict p v := by
  cases p with
  | save which n =>
    constructor
    · intro actions
      obtain ⟨_,ran⟩ := actions noHooks (fun _ => 0) 0
      have eq := Objects.Completion.normal.inj (save_iff.mp ran).1
      refine ⟨eq,?_⟩
      subst v
      intro id
      obtain ⟨_,ran⟩ := actions noHooks (fun _ => 0) id
      exact ⟨_,(save_iff.mp ran).2⟩
    · rintro ⟨rfl,restored⟩ call _ id
      obtain ⟨_,ok⟩ := restored id
      exact ⟨_,save_iff.mpr ⟨rfl,ok⟩⟩
  | readonly name n =>
    constructor
    · intro actions
      obtain ⟨_,ran⟩ := actions noHooks (fun _ => 0) 0
      obtain ⟨rfl,rfl,_⟩ := readonly_iff.mp (normal_iff.mp ran)
      have fixed := GlobalPrimitive.root_fixed name
      exact ⟨rfl,rfl,fun call => ⟨fixed.assign_iff.mpr rfl,fixed.load call⟩⟩
    · rintro ⟨rfl,rfl,_⟩ call _ _
      exact ⟨_,normal_iff.mpr (readonly_iff.mpr ⟨rfl,rfl,rfl⟩)⟩
  | alias form =>
    constructor
    · intro actions
      obtain ⟨_,ran⟩ := actions noHooks (fun _ => 0) 0
      obtain ⟨eq,ok⟩ := alias_iff.mp (normal_iff.mp ran)
      exact ⟨eq,_,ok⟩
    · rintro ⟨eq,_,ok⟩ call _ _
      exact ⟨_,normal_iff.mpr (alias_iff.mpr ⟨eq,ok⟩)⟩
  | compare keys =>
    constructor
    · intro actions
      obtain ⟨_,ran⟩ := actions noHooks (fun _ => 0) 0
      refine ⟨(visible_iff.mp (normal_iff.mp ran)).1,?_⟩
      intro slot
      obtain ⟨_,ran⟩ := actions noHooks slot 0
      exact ⟨_,(visible_iff.mp (normal_iff.mp ran)).2⟩
    · rintro ⟨eq,shown⟩ call slot _
      obtain ⟨_,ok⟩ := shown slot
      exact ⟨_,normal_iff.mpr (visible_iff.mpr ⟨eq,ok⟩)⟩

end JsProof.Test262.GlobalIdentityComposition
