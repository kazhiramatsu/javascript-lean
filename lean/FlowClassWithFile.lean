import FlowClassWithCommand

/-! Compose script fragments on one world, including chronological
    lookup, trap, getter and catch events. A top-level strict script is rejected. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProxyWith.ScopeFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Commands (receipt)

def Traced (s : World) (items : List Command) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile successful items) s)
    (Flow.VM.start (.done ()) t)

theorem traced_iff {s items t} : Traced s items t ↔ Ran s items t := by
  rw [Traced,Flow.VM.execution_iff]
  induction items generalizing s with
  | nil =>
    constructor
    · intro ok
      cases ok
      exact .done
    · intro ok
      cases ok
      exact .done
  | cons c rest ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,first,last⟩
      exact .more (successful_iff.mp first) (ih.mp last)
    · intro ok
      cases ok with
      | more first last => exact ⟨_,successful_iff.mpr first,ih.mpr last⟩

theorem joined {s xs ys t} :
    Traced s (xs ++ ys) t ↔ ∃ u, Traced s xs u ∧ Traced u ys t :=
  Flow.Series.trace_append

def Pass (helper : Helpers) (strict : Bool) (effective : String) : Prop :=
  strict = false ∧ ∃ ts p last, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.commands.any Command.scope = true ∧ Traced (start helper) p.commands last ∧
    last.events.any Event.observation = true

theorem pass_iff {helper strict effective} :
    Pass helper strict effective ↔ ProxyWith.Pass helper strict effective := by
  constructor
  · rintro ⟨mode,ts,p,t,l,r,used,ran,check⟩
    exact ⟨mode,ts,p,l,r,used,t,traced_iff.mp ran,check⟩
  · rintro ⟨mode,ts,p,l,r,used,t,ran,check⟩
    exact ⟨mode,ts,p,t,l,r,used,traced_iff.mpr ran,check⟩

theorem strict_rejected (helper effective) : ¬ Pass helper true effective :=
  fun pass => no_strict (pass_iff.mp pass)

end JsProof.Test262.ProxyWith.ScopeFlow
