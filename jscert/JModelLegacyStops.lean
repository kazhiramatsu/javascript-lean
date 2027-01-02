import JModelLegacyWalk
import FlowLaws

/-!
A descriptor masks higher prototypes even if its selected component is
absent. A missing descriptor does go to the parent. These laws use the
post-trap world for every transition, including a changed prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Accessors
open Objects (Heap ObjectId Key Descriptor Outcome)
open Objects.Legacy (Operations Method Action Side)
open Flow (Plan Runs System)
open Flow.ObjectEffect (Code next chain lift atomic)
open Flow.Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
  {ops : Operations S} {h t : Heap S} {out : Objects.Completion Objects.Value}
variable {p : Parts S Q R} {side : Side} {i n : Nat} {k : Key}

variable {u z : Heap S} {j : ObjectId} {d : Descriptor}

theorem stop (own : ops.own h i k = some (.normal (some d),u)) :
    Walk ops side k h i out t ↔ .normal (side.select d) = out ∧ u = t := by
  have hit : Walk ops side k h i (.normal (side.select d)) u :=
    terminates.mpr ⟨1,.found own⟩
  constructor
  · intro ok
    exact Flow.Runs.deterministic (Flow.VM.execution_iff.mp hit) (Flow.VM.execution_iff.mp ok)
  · rintro ⟨rfl,rfl⟩
    exact hit

theorem masked {setter : Option ObjectId} {a b : Bool}
    (own : ops.own h i k = some (.normal (some (.accessor none setter a b)),u)) :
    Walk ops .getter k h i out t ↔ .normal .undef = out ∧ u = t :=
  stop own

theorem parent (miss : ops.own h i k = some (.normal none,u))
    (next : ops.parent u i = some (.normal (some j),z)) :
    Walk ops side k h i out t ↔ Walk ops side k z j out t := by
  rw [terminates,terminates]
  constructor
  · rintro ⟨n,ok⟩
    cases ok with
    | ownError err | ownThrow err | found err => rw [miss] at err; cases err
    | parentError first err | parentThrow first err | endOfChain first err =>
      rw [miss] at first
      cases first
      rw [next] at err
      cases err
    | next first hit rest =>
      rw [miss] at first
      cases first
      rw [next] at hit
      cases hit
      exact ⟨_,rest⟩
  · rintro ⟨n,ok⟩
    exact ⟨n+1,.next miss next ok⟩

theorem cycle (miss : ops.own h i k = some (.normal none,u))
    (back : ops.parent u i = some (.normal (some i),h)) :
    ¬ Walk ops side k h i out t := by
  intro path
  obtain ⟨n,hit⟩ := terminates.mp path
  have no : ∀ m, Objects.Legacy.lookup ops side k h i m = none := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Objects.Legacy.lookup,miss]
      dsimp only [Bind.bind,Option.bind,Objects.Outcome.bind]
      rw [back]
      exact ih
  have bad := hit.run
  rw [no] at bad
  cases bad

end JsProof.JSCert.Registered.Accessors
