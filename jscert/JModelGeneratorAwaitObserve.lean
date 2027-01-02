import JModelGeneratorAwaitNested

/-!
Only a fulfilled promise with no pending or unhandled jobs permits
the final synchronous read. The declaration, allocation, assignment
and settlement are distinct stages in the same state history.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AwaitBinding
open Test262 GeneratorAwait Flow.Linear AsyncMachine
open GeneratorMeta (V)
open LiteralMethod (initial globalId)
abbrev Store := GeneratorAwait.World

def completion (h : Store) : Option V := do
  let .settled (.fulfilled (.scalar .undef)) ←
    h.extra.promises.lookup declared.extra.promises.fresh | none
  let [] := h.extra.promises.queue | none
  let [] := h.extra.promises.unhandled | none
  let [.body] := h.extra.events | none
  readGlobal h

def declare : Task Unit :=
  emit fun h => ((),h.setNode globalId (object "await" .undef false))

def nestedCall (star strict : Bool) (v : V) : Task V :=
  declare.bind fun _ => start.bind fun _ =>
  (invoke star strict v).bind fun _ => AsyncMachine.observe completion

variable {star strict : Bool} {v x : V} {t : Store}

theorem settlement : Ends (nestedCall star strict v) initial x t ↔
    Ends (invoke star strict v) pending () t ∧ completion t = some x := by
  have opened : Ends declare initial () declared := relation.mpr (runs_iff.mpr rfl)
  have created : Ends start declared () pending := relation.mpr (runs_iff.mpr rfl)
  rw [nestedCall,AsyncMachine.bind]
  constructor
  · rintro ⟨⟨⟩,_,first,tail⟩
    cases (unique opened first).2
    obtain ⟨⟨⟩,_,allocated,rest⟩ := AsyncMachine.bind.mp tail
    cases (unique created allocated).2
    obtain ⟨⟨⟩,_,invoked,final⟩ := AsyncMachine.bind.mp rest
    obtain ⟨seen,rfl⟩ := observe_iff.mp final
    exact ⟨invoked,seen⟩
  · rintro ⟨ok,seen⟩
    exact ⟨(),_,opened,AsyncMachine.bind.mpr
      ⟨(),_,created,AsyncMachine.bind.mpr ⟨(),_,ok,observe_iff.mpr ⟨seen,rfl⟩⟩⟩⟩

theorem nested_iff : (∃ t, Ends (nestedCall star strict v) initial x t) ↔
    observation star strict v = some x := by
  change _ ↔ (nested star strict v >>= completion) = some x
  constructor
  · rintro ⟨_,run⟩
    obtain ⟨step,seen⟩ := settlement.mp run
    exact GeneratorMeta.repack (invoked.mp step) seen
  · intro eq
    obtain ⟨t,step,seen⟩ := GeneratorMeta.unpack eq
    exact ⟨t,settlement.mpr ⟨invoked.mpr step,seen⟩⟩

theorem quiet (ok : Ends (nestedCall star strict v) initial x t) :
    t.extra.promises.lookup declared.extra.promises.fresh =
      some (.settled (.fulfilled (.scalar .undef))) ∧
    t.extra.promises.queue = [] ∧ t.extra.promises.unhandled = [] ∧
    t.extra.events = [.body] ∧ readGlobal t = some x := by
  have seen := (settlement.mp ok).2
  unfold completion at seen
  obtain ⟨state,hit,rest⟩ := GeneratorMeta.unpack seen
  split at rest
  · split at rest
    · split at rest
      · split at rest
        · exact ⟨hit,by assumption,by assumption,by assumption,rest⟩
        · cases rest
      · cases rest
    · cases rest
  · cases rest

end JsProof.JSCert.Registered.AwaitBinding
