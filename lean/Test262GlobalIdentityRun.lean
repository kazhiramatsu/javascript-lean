import Test262GlobalIdentityCall
import Test262GlobalPrimitiveCases

/-!
The Script result of try-finally is the original assignment's value. The three other programs finish via assertions returning undefined. The fixed data-property tests run only when strict code must reject the write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalIdentity
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey Store)
open Constants (Identity Addresses Site)

open GlobalPrimitive (num)
inductive Program where
  | save (which : Intrinsic) (rhs : Nat)
  | readonly (name : GlobalPrimitive.Name) (rhs : Nat)
  | alias (form : Form)
  | compare (keys : List Text)
  deriving Lean.ToExpr

def Program.strictOnly : Program → Bool
  | .readonly .. => true
  | _ => false

def Program.result : Program → V
  | .save _ rhs => num rhs
  | _ => .undef

def Program.ready : Program → Bool
  | .compare ks => GlobalVisibility.valid ks
  | _ => true

def approved (strictOnly : Bool) (p : Program) : Bool :=
  decide (p.strictOnly = strictOnly) && p.ready

def Executed (strict : Bool) : Program → V → Prop
  | .save which rhs,out => out = num rhs ∧ ∀ id, ∃ t,
      Restored (setup which id) 0 (varKey which.name) (varKey which.copy) (.object id) out t
  | .readonly name rhs,out => out = .undef ∧ strict = true ∧ ∀ call,
      GlobalPrimitive.Assign name (GlobalPrimitive.root name) 0 strict (num rhs) call
        (.typeError,GlobalPrimitive.root name) ∧
      Get call (GlobalPrimitive.root name) 0 name.key (.object 0) 1
        (.normal (.primitive name.value),GlobalPrimitive.root name)
  | .alias form,out => out = .undef ∧ ∃ h,
      Wrote unbound 0 (varKey "global") ((TopLevel.Goal.script strict).thisValue 0) true false h ∧
      Reads h (ascii "global") (.object 0) ∧ attempt form h = some (.typeError,h) ∧ Disabled form h
  | .compare keys,out => out = .undef ∧ ∀ slot, ∃ t, Visible strict (standardIds slot) keys t

theorem executes_iff (ok : p.strictOnly = true → strict = true) :
    p.ready = true ↔ Executed strict p p.result := by
  cases p with
  | save which rhs => exact ⟨fun _ => ⟨rfl,fun id => backed_up which id _⟩,fun _ => rfl⟩
  | readonly name rhs =>
    cases ok rfl
    have fixed := GlobalPrimitive.root_fixed name
    exact ⟨fun _ => ⟨rfl,rfl,fun call => ⟨fixed.assign_iff.mpr rfl,fixed.load call⟩⟩,fun _ => rfl⟩
  | alias form => exact ⟨fun _ => ⟨rfl,disabled form strict⟩,fun _ => rfl⟩
  | compare keys =>
    constructor
    · exact fun ready => ⟨rfl,fun slot => visible slot strict (GlobalVisibility.valid_iff.mp ready)⟩
    · rintro ⟨_,all⟩
      obtain ⟨t,observed⟩ := all (fun _ => 0)
      apply GlobalVisibility.valid_iff.mpr
      intro k mem
      obtain ⟨s,hit,_⟩ := observed.standard k mem
      exact ⟨s,hit⟩

structure Runs (strictOnly strict : Bool) (p : Program) : Prop where
  flags : p.strictOnly = strictOnly
  enabled : strictOnly = true → strict = true
  execution : Executed strict p p.result

theorem approved_iff (enabled : strictOnly = true → strict = true) :
    approved strictOnly p = true ↔ Runs strictOnly strict p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨mode,ready⟩
    exact ⟨mode,enabled,(executes_iff (fun eq => enabled (mode.symm.trans eq))).mp ready⟩
  · intro done
    exact ⟨done.flags,(executes_iff (fun eq => enabled (done.flags.symm.trans eq))).mpr done.execution⟩

end JsProof.Test262.GlobalIdentity
