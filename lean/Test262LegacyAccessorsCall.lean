import Test262LegacyAccessorsRun

/-!
Bind the evaluated call inputs to a derivation of the corresponding
legacy method. A result event records exactly the heap produced by that
derivation, including all effects of key conversion and trap dispatch.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.LegacyAccessors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Legacy (Method Side)
open ObjectLineage (globalId objectParent functionParent)
open ObjectBox (Brand)

variable {c : Call} {h t : World} {a : Inputs} {r : Objects.Completion V}
  {v : V} {e : Term}

def Call.Supplied (c : Call) (h : World) (a : Inputs) : Prop :=
  c.callee.resolve h = some (a.method,a.receiver) ∧
  ∃ intermediate, evaluate h c.property = some (a.property,intermediate) ∧
    evalArg intermediate c.argument = some (a.argument,a.heap)

theorem inputs_iff : c.inputs h = some a ↔ c.Supplied h a := by
  rw [Call.inputs]
  constructor
  · intro ok
    obtain ⟨⟨m,receiver⟩,resolved,ok⟩ := unpack ok
    obtain ⟨⟨k,s⟩,property,ok⟩ := unpack ok
    obtain ⟨⟨arg,u⟩,argument,ok⟩ := unpack ok
    cases ok
    exact ⟨resolved,s,property,argument⟩
  · rintro ⟨resolved,s,property,argument⟩
    exact repack resolved (repack property (repack argument rfl))

def Call.Executed (c : Call) (h : World) (r : Objects.Completion V) (t : World) : Prop :=
  ∃ a u, c.Supplied h a ∧
    Legacy.Executes operations a.heap a.method a.receiver a.property a.argument (r,u) ∧
    t = a.log r u

theorem call_iff : c.run h = some (r,t) ↔ c.Executed h r t := by
  rw [Call.run]
  constructor
  · intro ok
    obtain ⟨a,inputs,ok⟩ := unpack ok
    obtain ⟨⟨result,u⟩,ran,ok⟩ := unpack ok
    cases ok
    exact ⟨a,u,inputs_iff.mp inputs,Legacy.run_iff.mp ran,rfl⟩
  · rintro ⟨a,u,inputs,ran,rfl⟩
    exact repack (inputs_iff.mpr inputs) (repack (Legacy.run_iff.mpr ran) rfl)

def Term.Normal (h : World) (e : Term) (v : V) (t : World) : Prop :=
  match e with
  | .expr x => evaluate h x = some (v,t)
  | .invoke action => action.Executed h (.normal v) t

theorem term_iff : e.normal h = some (v,t) ↔ e.Normal h v t := by
  cases e with
  | expr => exact Iff.rfl
  | invoke action =>
    rw [Term.normal,Term.Normal]
    constructor
    · intro ok
      obtain ⟨⟨r,u⟩,ran,ok⟩ := unpack ok
      cases r with
      | normal w => cases ok; exact call_iff.mp ran
      | _ => cases ok
    · intro eq
      exact repack (call_iff.mpr eq) rfl

theorem invocation_origin (ran : c.Executed h r t) :
    ∃ a u, c.Supplied h a ∧
      Legacy.Executes operations a.heap a.method a.receiver a.property a.argument (r,u) ∧
      t.nodes = u.nodes ∧
      t.extra.events = .action a.method a.receiver a.property a.argument r :: u.extra.events := by
  obtain ⟨a,u,inputs,action,rfl⟩ := ran
  exact ⟨a,u,inputs,action,rfl,rfl⟩
end JsProof.Test262.LegacyAccessors
