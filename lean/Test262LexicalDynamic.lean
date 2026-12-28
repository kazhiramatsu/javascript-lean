import Test262LexicalDynamicRead
import Test262LexicalDynamicLaws

/-!
Dynamic-code and declaration-only profiles are disjoint. The admissible Script mode is part of the public proposition, as are the concrete poststate and completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalDynamic
open AsyncFromSync (lexAll)

def Pass (mode : Mode) (strict : Bool) (source : String) : Prop :=
  allowed mode strict = true ∧
  ∃ ts p, LexedWith lexAll strict source ts ∧ read mode ts = some p ∧
    run strict p = some (required p)

theorem pass {mode strict} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : read mode ts = some p)
    (ok : check p = true) (allow : allowed mode strict = true) :
    Pass mode strict (script strict raw) := by
  refine ⟨allow,ts,p,lexedWith lexAll bind comment tokens strict,parsed,?_⟩
  apply check_iff.mp ok
  rw [(read_iff.mp parsed).2]
  exact allow

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) :=
  pass bind comment tokens parsed ok (by cases strict <;> rfl)

theorem replay {mode strict source} (ok : Pass mode strict source) :
    allowed mode strict = true ∧
    ∃ ts p, LexedWith lexAll strict source ts ∧ read mode ts = some p ∧
      check p = true ∧ run strict p = some (required p) := by
  obtain ⟨h,ts,p,lexed,parsed,evaluated⟩ := ok
  exact ⟨h,ts,p,lexed,parsed,check_iff.mpr (complete p),evaluated⟩

theorem no_strict_direct (source) : ¬Pass .direct true source :=
  fun h => Bool.false_ne_true h.1

theorem no_strict_names (source) : ¬Pass .names true source :=
  fun h => Bool.false_ne_true h.1

theorem no_sloppy_call (source) : ¬Pass .strict false source :=
  fun h => Bool.false_ne_true h.1

end JsProof.Test262.LexicalDynamic
