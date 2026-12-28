import Test262IntlBrandLift

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlBrand
open Objects
open GeneratorMeta (key ascii num flag str V)
open IntrinsicOwn (HasSlot Reads)
open Objects.Iteration

inductive Body where
  | calls (years : Bool)
  | iteration
  deriving Lean.ToExpr

structure Program where
  site : Site
  body : Body
  deriving Lean.ToExpr

def run (s : Site) : Body → Bool
  | .calls years => (sequence s years empty inputs (ready s)).isSome
  | .iteration => installed s && (loop s empty).isSome

def check (p : Program) := p.site.admitted && run p.site p.body

def Execution (strict : Bool) (s : Site) : Body → Prop
  | .calls years =>
    ∃ t, ∀ slots, Compatible s slots → Sequence s years slots inputs (ready s) t
  | .iteration =>
    ∃ z, ∀ slots, Compatible s slots → Iterated strict s slots z

private theorem witness {α : Type} {o : Option α} (hit : o.isSome = true) : ∃ x, o = some x := by
  cases o with
  | none => cases hit
  | some x => exact ⟨x,rfl⟩

theorem completed (strict : Bool) {s body} (ok : run s body = true) : Execution strict s body := by
  cases body with
  | calls years =>
    obtain ⟨u,done⟩ := witness ok
    exact ⟨u,fun _ valid => (executed done).lift (Nat.le_refl _) valid⟩
  | iteration =>
    rw [run,Bool.and_eq_true] at ok
    obtain ⟨z,done⟩ := witness ok.2
    have walk := ArrayBody.drained done
    exact ⟨z,fun _ valid => iterated strict ok.1
      (liftWalk walk valid (fun _ mem => mem)).run⟩

structure Verified (strict : Bool) (p : Program) : Prop where
  listed : p.site.Listed
  binding : ∀ (S : Type) (realm : Realm) (h : Heap S), Live realm p.site h →
    Resolved strict realm p.site h (prepare realm p.site h)
  actual : Resolved strict r p.site (initial p.site) (ready p.site)
  installed : Execution strict p.site p.body
  optional : ∀ (S : Type) (realm : Realm) (h : Heap S) o, p.site.guarded = true →
    h.node realm.holder = some o → o.own (key p.site.name) = none →
    IntrinsicOwn.getOwnDescriptor h realm.holder realm.objectProto (key p.site.name) =
      some (.normal .undef,h) ∧ IntlGetter.Constant strict {} (key "propdesc") .undef ∧
      IntlGetter.Form.ifGetter.enters .undef = false
  freshSymbol : ∀ w : Symbols.Constant, Symbols.firstFree ≠ w.id

theorem verified (strict : Bool) {p} (ok : check p = true) : Verified strict p := by
  rw [check,Bool.and_eq_true] at ok
  refine ⟨listed ok.1,fun _ _ _ live => resolves strict live,resolves strict (live p.site),
    completed strict ok.2,?_,distinct⟩
  intro S realm h o guarded node missing
  exact (skips (r := realm) (s := p.site) strict guarded node missing).2

end JsProof.Test262.IntlBrand
