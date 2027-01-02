import JModelJSONCommands
import Test262JSONStringProxy

/-!
The proxy table changes only on declaration. Emitting text or catching
TypeError carries the actual post-call heap to the next statement.
Revoked non-callable replacers fail before wrapper allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONProxyFile
open Test262 Objects JSONStringProxy
open JSONStringRealm (localValue)
open JSONStringValue (evaluate)
open AsyncMachine (Ends)

def declaration (s : World) (name : String) (arg : JSONStringValue.Term) (style : Style)
    (form : Form) (u : World) :=
  localValue s.heap name = none ∧ ∃ target h,
    Ends (JSONCommands.operand evaluate arg) s.heap (.object target) h ∧
      u = install s.slots h name target style form

theorem declared {s name arg style form u} :
    declaration s name arg style form u ↔ Declaration s name arg style form u :=
  and_congr .rfl (exists_congr fun _ => exists_congr fun _ =>
    and_congr ImmutableMachine.action .rfl)

def call (s : World) (a : JSONStringify.Args) :=
  JSONCommands.call evaluate (ops s.slots) 64 0 a.value a.replacer a.space

theorem called {s a out} : JSONEffect.Emit (call s a) s.heap out ↔ Called s a out :=
  JSONCommands.apply_call

theorem revoked {slots i} (h : JSONStringRealm.State)
    (dead : link slots i = .revoked) (notFunction : JSONStringRealm.callable h i = false)
    (n proto v space) :
    Ends (JSONSetupPlan.run (ops slots h) n proto v (.object i) space) h .typeError h :=
  JSONSetupPlan.run_iff.mpr (revoked_replacer h dead notFunction n proto v space)

inductive Move : JSONStringProxy.Statement → World → World → Prop where
  | make : declaration s name arg style form u → Move (.make name arg style form) s u
  | text : JSONEffect.Emit (call s args) s.heap (.normal (some result),h) →
      Move (.test args (.text result)) s {s with heap := h}
  | typeError : JSONEffect.Emit (call s args) s.heap (.typeError,h) →
      Move (.test args .typeError) s {s with heap := h}

theorem move {x s t} : Move x s t ↔ JSONStringProxy.Step s x t := by
  constructor
  · intro h
    cases h with
    | make setup => exact .make (declared.mp setup)
    | text ran => exact .text (called.mp ran)
    | typeError ran => exact .typeError (called.mp ran)
  · intro h
    cases h with
    | make setup => exact .make (declared.mpr setup)
    | text ran => exact .text (called.mpr ran)
    | typeError ran => exact .typeError (called.mpr ran)

theorem sequence {s xs t} : JSONSeries.Trace Move s xs t ↔ Sequence s xs t := by
  refine JSONCommands.steps (next := fun x i j => JSONStringProxy.Step i x j) move ?_ ?_
  · intros
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .nil
  · intros
    constructor
    · intro h
      cases h with
      | cons a b => exact ⟨_,a,b⟩
    · rintro ⟨_,a,b⟩; exact .cons a b

def Evidence (p : JSONStringProxy.Program) := JSONSeries.Covered Move initial p

theorem evidence_iff {p} : Evidence p ↔ Verified p := exists_congr fun _ => sequence

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONStringProxy.Pass strict src ↔ Accepted sys s JSONStringProxy.lexAll JSONStringProxy.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mp d⟩⟩

end JsProof.JSCert.Registered.JSONProxyFile
