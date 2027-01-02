import JModelLegacyTerms
import FlowSeries

/-!
Keep the helper's deletion and every call in the shared store. Check the
callback validity bit after each command, before a following command
could hide a failed observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Accessors
open Test262 Test262.LegacyAccessors
open GeneratorMeta (V)
open Flow (Plan Runs System)
open Flow.ObjectEffect (normal normal_iff)
variable {Q R : Type} {sys : System World Q R}
  {h t : World} {r : Response} {v : V} {c : LegacyAccessors.Call}

variable {p : Parts LegacyAccessors.State Q R} {line : Command}

def assign (p : Parts LegacyAccessors.State Q R) (x : String) (e : Term) : Task Q R Unit :=
  (term p e).bind fun a => Flow.ObjectEffect.prepare (fun u => LegacyAccessors.assign u x a)

theorem assigned (m : Matches sys operations p) {x : String} {e : Term} :
    Runs sys (assign p x e) h () t ↔
      ∃ v s, e.Normal h v s ∧ LegacyAccessors.assign s x v = some t := by
  rw [assign,Runs.bind_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr (value m) Flow.ObjectEffect.prepare_iff

def phase (p : Parts LegacyAccessors.State Q R) : Command → Task Q R Unit
  | .declare _ none => .done ()
  | .declare x (some e) | .assign (some x) e => assign p x e
  | .assign none e => (term p e).bind fun _ => .done ()
  | .same x y => compare p x y
  | .throws test c => trap p test c
  | .verify x k wanted => Flow.ObjectEffect.prepare (fun h => verify h x k wanted)

theorem phased (m : Matches sys operations p) : Runs sys (phase p line) h () t ↔ Phase h line t := by
  cases line with
  | declare x init =>
    cases init with
    | none => rw [phase,Phase,Runs.done_iff,and_iff_right rfl,eq_comm]
    | some => exact assigned m
  | assign dest e =>
    cases dest with
    | some => exact assigned m
    | none =>
      rw [phase,Phase,Runs.bind_iff]
      constructor
      · rintro ⟨_,_,run,done⟩
        cases done
        exact ⟨_,(value m).mp run⟩
      · rintro ⟨_,run⟩
        exact ⟨_,_,(value m).mpr run,.done⟩
  | same => exact compared m
  | throws => exact caught m
  | verify => rw [phase,Phase,Flow.ObjectEffect.prepare_iff,verify_iff]

def command (p : Parts LegacyAccessors.State Q R) (line : Command) : Task Q R Unit :=
  (phase p line).bind fun _ =>
    Flow.ObjectEffect.inspect (fun h => decide (h.extra.invalid = false))

theorem step (m : Matches sys operations p) :
    Runs sys (command p line) h () t ↔ LegacyAccessors.Step h line t := by
  rw [command,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,ok,post⟩
    obtain ⟨valid,rfl⟩ := Flow.ObjectEffect.inspect_iff.mp post
    exact ⟨(phased m).mp ok,of_decide_eq_true valid⟩
  · rintro ⟨run,valid⟩
    exact ⟨(),_,(phased m).mpr run,Flow.ObjectEffect.inspect_iff.mpr ⟨decide_eq_true valid,rfl⟩⟩

end JsProof.JSCert.Registered.Accessors
