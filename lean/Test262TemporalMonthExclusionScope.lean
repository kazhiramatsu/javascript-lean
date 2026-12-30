import Test262TemporalMonthExclusionReject

/-!
Model var i as a global Script property. Each update reads the
new value back, preserving the immutable calendar binding and all
other global properties in both modes.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthExclusion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthBound
open TemporalMonthBound (Mode excluded LiteralObject OptionsObject)
open TemporalInvalid (Realm Site Live)
open TemporalLunarDelta (numeric)
open GeneratorMeta (ascii key)
open Objects.Intl
open TopLevel (Env)
open TemporalChain (Vars Write Declare)

variable {S : Type} {w t : World S} {r : Realm} {p : Program} {f : Family}
variable {x : Request} {inside : Bool} {i : Nat}

def scope : Env := ⟨{},[(key "calendar",⟨some (GeneratorMeta.str "hebrew"),false⟩)]⟩
def index := key "i"
def number (n : Nat) : Objects.Value := .primitive (.number (.ofNat n))

structure Cell (strict : Bool) (e : Env) (n : Nat) : Prop where
  vars : Vars [index] e
  immutable : e.locals = scope.locals
  read : e.read (.script strict) index = some (number n)

theorem start (strict : Bool) : ∃ e a, Declare strict scope [index] e ∧
    Write strict e index (number 1) a ∧ Cell strict a 1 := by
  have new : ∀ k ∈ [index], TopLevel.find k scope.locals = none ∧ scope.target.own k = none := by
    intro k h
    rw [List.mem_singleton] at h
    subst k
    exact ⟨rfl,rfl⟩
  obtain ⟨e,decl,vars,kept,_⟩ := TemporalChain.declare strict (by decide) (by rfl) new
  obtain ⟨a,init,ready⟩ := TemporalChain.write strict (number 1) vars (.head _)
  exact ⟨e,a,decl,init,ready,init.locals.trans kept,init.read⟩

theorem advance {strict : Bool} {e : Env} (input : Cell strict e i) :
    ∃ g, Write strict e index (number (i+1)) g ∧ Cell strict g (i+1) := by
  obtain ⟨g,save,ready⟩ := TemporalChain.write strict (number (i+1)) input.vars (.head _)
  exact ⟨g,save,ready,save.locals.trans input.immutable,save.read⟩

end JsProof.Test262.TemporalMonthExclusion
