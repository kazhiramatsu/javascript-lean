import Test262CallbackBranchTrace

/-! Every checked script contains a conditional callback declaration.
The entire file, including ordinary callbacks and subsequent assertions,
is executed against a single heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BranchScripts

def Pass (strictMode : Bool) (effective : String) : Prop :=
  ∃ ts ss, LexedWith lexAll strictMode effective ts ∧ parse ts = some ss ∧ ss ≠ [] ∧
    ss.any conditional = true ∧ CallbackScripts.Completes ss

theorem pass {src header body : String} {ts : Lex.Tokens}
    {ss : List Statement} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check ss = true) (strictMode : Bool) :
    Pass strictMode (script strictMode src) :=
  ⟨ts,ss,lexedWith lexAll bind comment tokens strictMode,parsed,nonempty,conditioned parsed,
    (CallbackScripts.completes_iff ss).mp ok⟩

end JsProof.Test262.BranchScripts
