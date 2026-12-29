import Test262JSONIgnoredKeysWorld

/-! Require the actual empty PropertyList and the unique initial
toJSON lookup. A correct final string alone is insufficient. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONIgnoredKeys
open Objects
open Values (Text)
open JSONTrap (State proxyId)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

structure Program where
  allowed : Text
  items : List Item
  expected : Text
  deriving Repr, Lean.ToExpr

def settings : JSONWrite.Settings := {filter := .list []}

def noKeys : Objects.Completion JSONWrite.Settings → Bool
  | .normal ⟨.list [],[]⟩ => true
  | _ => false

theorem empty_filter {r} (ok : noKeys r = true) : r = .normal settings := by
  cases r with
  | normal cfg =>
    obtain ⟨f,gap⟩ := cfg
    cases f with
    | list keys => cases keys <;> cases gap <;> first | rfl | cases ok
    | _ => cases ok
  | _ => cases ok

def initialState (r : Roots) : State := JSONReviver.initial r.state {}

def verify (p : Program) : Option Unit := do
  let (i,r) ← build p.items
  let ops := api r p.allowed
  let (cfg,t) ← JSONSetup.plan ops (initialState r) (.object i) .undef
  guard (noKeys cfg)
  let (result,u) ← JSONWrite.start ops.writer 3 settings 0 t (.object proxyId)
  guard (decide (result = .normal (some p.expected) ∧
    u.extra.returns = [(proxyId,JSONWrite.field)]))

def check (p : Program) := (verify p).isSome

def Verified (p : Program) :=
  ∃ i r t u, build p.items = some (i,r) ∧
    JSONSetup.Plan (api r p.allowed) (initialState r) (.object i) .undef (.normal settings,t) ∧
    JSONSetup.Run (api r p.allowed) 3 0 (initialState r) (.object proxyId) (.object i)
      .undef (.normal (some p.expected),u) ∧
    u.extra.returns = [(proxyId,JSONWrite.field)]

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases ran : verify p with
  | none => rw [ran] at ok;cases ok
  | some _ =>
    unfold verify at ran
    obtain ⟨⟨i,r⟩,built,ran⟩ := bind_some_iff.mp ran
    obtain ⟨⟨cfg,t⟩,planned,ran⟩ := bind_some_iff.mp ran
    obtain ⟨_,checked,ran⟩ := bind_some_iff.mp ran
    obtain ⟨⟨result,u⟩,written,test⟩ := bind_some_iff.mp ran
    obtain ⟨same,trace⟩ := of_decide_eq_true (acceptedGuard test)
    rw [empty_filter (acceptedGuard checked)] at planned
    rw [same] at written
    have plan := (JSONSetup.plan_model _ _ _ _).mp planned
    exact ⟨i,r,t,u,built,plan,.normal plan (JSONWrite.start_iff.mp written),trace⟩

end JsProof.Test262.JSONIgnoredKeys
