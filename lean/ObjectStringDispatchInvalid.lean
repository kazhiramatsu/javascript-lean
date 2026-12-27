import ObjectStringDispatchLaws

/-! Successful flags preflight followed by an unsuccessful GetMethod
under either edition. The failing check retains exactly the state
returned by the single protocol property read. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Protocol
open Values (Text)
variable {S : Type} {ops : Ops S} {h t u final : Heap S} {a : Input}

theorem not_callable (read : getV ops u a = some (.normal f,final))
    (present : nullish f = false) (bad : ops.strings.conversion.callable final f = false) :
    Fetched ops a u (.typeError,final) :=
  .normal read (.invalid present bad)

theorem fetched_after_flags {s : Text}
    (receiver : nullish a.receiver = false) (subject : a.pattern = .object i)
    (required : a.method.global = true)
    (pattern : ops.strings.isRegExp h (.object i) = some (.normal true,t))
    (lookup : ops.strings.conversion.get t i flags = some (.normal (.primitive (.text s)),u))
    (rendered : toText ops.strings u (.primitive (.text s)) = some (.normal s,u))
    (global : s.contains 103 = true) (ed : Edition) :
    run ed ops a h = fetch ops a u := by
  rw [flags_first receiver subject required pattern,lookup]
  change render _ _ (.primitive (.text s)) _ = _
  rw [render]
  change bind (toText _ _ _) _ = _
  rw [rendered]
  change inspect _ _ s _ = _
  rw [inspect,global]
  rfl

theorem invalid_after_flags {s : Text}
    (receiver : nullish a.receiver = false) (subject : a.pattern = .object i)
    (required : a.method.global = true)
    (pattern : ops.strings.isRegExp h (.object i) = some (.normal true,t))
    (lookup : ops.strings.conversion.get t i flags = some (.normal (.primitive (.text s)),u))
    (rendered : toText ops.strings u (.primitive (.text s)) = some (.normal s,u))
    (global : s.contains 103 = true)
    (method : getV ops u a = some (.normal f,final))
    (present : nullish f = false) (bad : ops.strings.conversion.callable final f = false)
    (ed : Edition) : Executed ed ops a h (.typeError,final) := by
  apply run_iff.mp
  rw [fetched_after_flags receiver subject required pattern lookup rendered global]
  exact fetch_iff.mpr (not_callable method present bad)

end JsProof.Objects.Strings.Protocol
