import FlowClassRegExpUnicodeAudit

/-! Follow the concrete exec branch down to the allocation rather
    than inferring liveness from a brand assertion. A locked lastIndex
    or a miss gives no spurious array. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeExec.ExecFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World getter wrapperPrototype)
open StringScripts.StringFlow (Code V fire fires allocate)
open Values (Text Datum)
open RegExpMatch.AccessFlow (load load_effect path_effect resolves)
open RegExpCursor (Context)
open RegExpUnicode (Edition)
variable {h t : World} {i : ObjectId} {book : Edition} {c : Context} {s : Text}

open RegExpCore (Committed)
open RegExpSteps (ops)

theorem committed_live {p source j result}
    (ok : Committed ops p source i result h (.normal (some j),t)) :
    (t.node j).isSome = true := by
  unfold Committed at ok
  split at ok
  · cases ok with
    | normal _ written =>
      split at written
      · cases written with
        | found _ _ read _ => rw [read];rfl
      · cases written
  cases ok with
  | found _ _ read _ => rw [read];rfl

theorem returned_live {out} (ok : Called book c h s (out,t)) : Live t out := by
  intro j eq
  subst out
  cases ok with
  | normal _ hit =>
    cases hit.2 with
    | normal _ converted =>
      cases converted with
      | normal _ committed =>
        obtain ⟨_,_,_,done⟩ := committed
        exact committed_live done

theorem checked_all {out gs z} (ok : Called book c h s (out,t)) :
    Runs machine (inspectAll i out gs) t () z ↔ (∀ g ∈ gs, Observed i t out g) ∧ z = t :=
  inspect_iff (allocation ok) (returned_live ok)

end JsProof.Test262.RegExpUnicodeExec.ExecFlow
