import FlowClassTagBrand

/-! Derive the complete tag computation, including primitive boxing.
    Exceptional exits carry their own heap, and the size condition is
    needed only for the paths that actually examine a brand. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.OrdinaryTag
open Objects (Heap)
open Objects.Tagging (Operations surround ascii)
open Linear (Code effect machine sequence effect_of_implements)
variable {S : Type} {ops : Operations S} {read : Reader S Empty Empty}

def showTag (ops : Operations S) (read : Reader S Empty Empty) (v : Objects.Value) :
    Code (Heap S) (Objects.Completion Objects.Value) :=
  if v = .undef then .done (.normal (surround (ascii "Undefined")))
  else if v = .primitive .null then .done (.normal (surround (ascii "Null")))
  else (PrototypeGraph.coerce ops.realm v).bind fun
    | .normal i => display ops read i
    | _ => .blocked "missing object wrapper"

theorem show_effect (ok : Reads machine ops read) (v h) :
    effect (showTag ops read v) h = Objects.Tagging.run ops h v := by
  rw [showTag,Objects.Tagging.run]
  by_cases undef : v = .undef
  · rw [ite_eq_left undef,ite_eq_left undef]
    rfl
  rw [ite_eq_right undef,ite_eq_right undef]
  by_cases null : v = .primitive .null
  · rw [ite_eq_left null,ite_eq_left null]
    rfl
  rw [ite_eq_right null,ite_eq_right null,sequence,PrototypeGraph.coerce_effect]
  cases Objects.Lineage.coerce ops.realm h v with
  | none => rfl
  | some p =>
    rcases p with ⟨r,t⟩
    cases r with
    | normal i => exact display_effect ok i t
    | _ => rfl

theorem show_trace (ok : Reads machine ops read) {h v r t} :
    VM.Trace Linear.expansion (VM.start (showTag ops read v) h)
      (VM.start (.done r) t) ↔
      Objects.Tagging.Sufficient ops h v ∧ Objects.Tagging.Describes ops h v (r,t) := by
  rw [Linear.trace_iff,show_effect ok,Objects.Tagging.checked_iff]

theorem same_tag (ok : Reads machine ops read) {h v r t} :
    VM.Trace Linear.expansion (VM.start (showTag ops read v) h)
      (VM.start (.done r) t) ↔
    VM.Trace Linear.expansion (VM.start (compile ops read v) h)
      (VM.start (.done r) t) := by
  rw [Linear.trace_iff,Linear.trace_iff,show_effect ok,effect_of_implements (compiled ok v)]

end JsProof.Flow.OrdinaryTag
