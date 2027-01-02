import JModelUint8Gate
import Test262Uint8Decode

/-!
Run a codec's option getter VM on its own freshly created heap. Return
the observed heap to the caller without replacing the script's log.
The view and the getter trace are checked before opening a decoder.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8DecodeEntry
open Test262 Objects Objects.Uint8Text Test262.Uint8Store
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Uint8Guard (Config)
open Uint8Encode (Memory)
variable {S W A : Type} {s t : S} {a : A} {w w' : W}

def separate (s : S) : Code S A → Code W (A × S)
  | .done a => .done (a,s)
  | .blocked reason => .blocked reason
  | .read k => .read fun _ => separate s (k s)
  | .write u next => .read fun _ => separate u next
  | .request q _ => nomatch q

theorem separate_eq (p : Code S A) :
    effect (separate s p) w = (effect p s).map fun r => (r,w) := by
  induction p generalizing s with
  | done a => rfl
  | blocked => rfl
  | read k ih => exact ih s
  | write u p ih => exact ih
  | request q _ => exact nomatch q

theorem separate_iff {p : Code S A} :
    Ends (separate s p) w (a,t) w' ↔ Ends p s a t ∧ w = w' := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,separate_eq,
    AsyncMachine.relation,Flow.Linear.runs_iff]
  cases effect p s with
  | none => exact ⟨fun h => (by cases h),fun h => by cases h.1⟩
  | some r => rw [Option.map_some,Option.some.injEq,Prod.mk.injEq,Option.some.injEq]

variable {q : Uint8Decode.Request} {c : Config}

def prepare (q : Uint8Decode.Request) :=
  Uint8Gate.prepare q.env q.method q.receiver (.primitive (.text q.input))
    (Uint8Encode.argument q.opts)

def setup (q : Uint8Decode.Request) : Code W Config :=
  (separate q.initial (prepare q)).bind fun pair =>
    match pair with
    | (.normal ⟨c,v⟩,h) =>
      if v = q.view ∧ h.extra = Memory.mk q.data q.log then .done c
      else .blocked "bad view or getter log"
    | _ => .blocked "option read failed"

theorem setup_eq :
    effect (setup q) w = (Uint8Decode.setup q).map fun cfg => (cfg,w) := by
  rw [setup,Flow.Linear.sequence,separate_eq,prepare,Uint8Gate.effect_eq,Uint8Decode.setup]
  unfold Uint8Decode.Request.read
  cases Uint8Guard.prepare q.env q.method q.receiver (.primitive (.text q.input))
      (Uint8Encode.argument q.opts) q.initial with
  | none => rfl
  | some pair =>
    obtain ⟨o,h⟩ := pair
    cases o with
    | normal ready =>
      obtain ⟨cfg,v⟩ := ready
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      by_cases h : v = q.view ∧ h.extra = Memory.mk q.data q.log
      · rw [ite_eq_left h,ite_eq_left h]; rfl
      · rw [ite_eq_right h,ite_eq_right h]; rfl
    | _ => rfl

theorem captured : Uint8Decode.Accepted q c ↔
    ∃ h, Ends (prepare q) q.initial (.normal ⟨c,q.view⟩) h ∧
      h.extra = Memory.mk q.data q.log :=
  exists_congr fun _ => and_congr Uint8Gate.prepared.symm Iff.rfl

end JsProof.JSCert.Registered.Uint8DecodeEntry
