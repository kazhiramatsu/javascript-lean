import Test262WithStrictRead

/-!
The outer Script and the Function body are separate parse goals. Only the two constructor profiles need permission to compile strings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithStrict
open AsyncFromSync (lexAll)

def Pass (mode : Mode) (strict : Bool) (source : String) : Prop :=
  allowed mode strict = true ∧
  ∃ ts p, LexedWith lexAll strict source ts ∧ read mode ts = some p ∧ Observed strict p

theorem pass {mode strict} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : read mode ts = some p)
    (ok : check p = true) (allow : allowed mode strict = true) :
    Pass mode strict (script strict raw) := by
  have fits : allowed (family p) strict = true := by
    rw [(read_iff.mp parsed).2]
    exact allow
  exact ⟨allow,ts,p,lexedWith lexAll bind comment tokens strict,parsed,
    (check_iff fits).mp ok⟩

theorem replay {mode strict source} (ok : Pass mode strict source) :
    allowed mode strict = true ∧
    ∃ ts p, LexedWith lexAll strict source ts ∧ read mode ts = some p ∧
      check p = true ∧ Observed strict p := by
  obtain ⟨h,ts,p,lexed,parsed,evaluated⟩ := ok
  have fits : allowed (family p) strict = true := by
    rw [(read_iff.mp parsed).2]
    exact h
  exact ⟨h,ts,p,lexed,parsed,(check_iff fits).mpr evaluated,evaluated⟩

theorem no_strict_statement (s) : ¬Pass .statement true s :=
  fun h => Bool.false_ne_true h.1

theorem no_strict_rejected (s) : ¬Pass .rejected true s :=
  fun h => Bool.false_ne_true h.1

theorem no_sloppy_constructor (s) : ¬Pass .strict false s :=
  fun h => Bool.false_ne_true h.1

end JsProof.Test262.WithStrict
