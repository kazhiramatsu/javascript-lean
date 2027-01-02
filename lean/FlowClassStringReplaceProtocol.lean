import FlowClassStringReplaceFallback

/-! Restrict this path to protocol fallback. A returned custom hook
    result, type error, or thrown value has its own earlier protocol
    derivation and cannot fall through to the plain replacement path. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.CallReplacement
open Objects
open Objects.Strings.Replacement (Mode)
open Values (Text)
open Linear (effect sequence machine effect_of_implements)
open ObjectEffect (next chain)
open TextReplacement (findAll indices)
variable {S : Type} {m : Coercion.Methods S Empty Empty} {ops : Strings.Ops S}

open Objects.Strings.Protocol (Edition)

def dispatch (ed : Edition) (methods : StringProtocol.Methods S)
    (lib : Strings.Protocol.Ops S) (r : Strings.Replacement.Request) : Program S :=
  (StringProtocol.run ed methods lib r.input).bind fun
  | .normal none => fallback methods.strings.conversion lib.strings r
  | _ => .blocked "no ordinary fallback"

variable {methods : StringProtocol.Methods S} {lib : Strings.Protocol.Ops S}

theorem dispatched (ok : StringProtocol.Models methods lib) {ed r h out t} :
    Runs machine (dispatch ed methods lib r) h out t ↔
      Strings.Replacement.Dispatched ed lib r h out ∧ out.heap = t := by
  rw [dispatch,Runs.bind_iff]
  constructor
  · rintro ⟨((_|v)|_|_),u,entry,tail⟩
    · obtain ⟨ran,rfl⟩ := (fallback_iff (ops := lib.strings) ok.methods.convert).mp tail
      exact ⟨⟨u,(StringProtocol.executed ok).mp entry,ran⟩,rfl⟩
    all_goals cases tail
  rintro ⟨⟨u,entry,run⟩,rfl⟩
  exact ⟨_,u,(StringProtocol.executed ok).mpr entry,
    (fallback_iff (ops := lib.strings) ok.methods.convert).mpr ⟨run,rfl⟩⟩

theorem dispatch_exact (ok : StringProtocol.Models methods lib) {ed r h out t} :
    Runs machine (dispatch ed methods lib r) h out t ↔
      Strings.Replacement.dispatch ed lib r h = some out ∧ out.heap = t := by
  rw [dispatched ok,Strings.Replacement.dispatch_iff]

end JsProof.Flow.CallReplacement
