import Test262ForOfResizeScript

/-!
The executable checker and the operational claim agree on the
same complete script. Every command has a semantic execution for any
element kind and a corresponding memory trace for either byte order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Resize
open JsProof.Objects.DataViews (Bytes)
open JsProof.Objects.TypedArrays (Element Fixed SetRead Witness View)
open JsProof.Objects.Resizable (Block)
open TypedArrayResize (format)

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts ps, LexedWith lex strict source ts ∧ parse ts = some ps ∧ Verified ps

theorem pass_both {raw header body : String} {ts ps}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some ps)
    (ok : check ps = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,ps,lexedWith lex bind comment tokens strict,parsed,(check_iff _).mp ok⟩

theorem replay {strict source} (ok : Pass strict source) :
    ∃ ts ps, LexedWith lex strict source ts ∧ parse ts = some ps ∧ check ps = true ∧
      ∀ little float16, Family ps little (constructors float16) := by
  obtain ⟨ts,ps,lexed,parsed,verified⟩ := ok
  exact ⟨ts,ps,lexed,parsed,(check_iff _).mpr verified,
    fun little float16 => all_kinds verified little (constructors float16)⟩

theorem checked {strict source} (ok : Pass strict source) :
    ∃ ts ps, LexedWith lex strict source ts ∧ parse ts = some ps ∧ ps ≠ [] ∧
      ∀ p ∈ ps, ∀ e, ∃ r n, evaluate p e = some r ∧ Measured p e r n := by
  obtain ⟨ts,ps,lexed,parsed,nonempty,checks⟩ := ok
  refine ⟨ts,ps,lexed,parsed,nonempty,?_⟩
  intro p member e
  obtain ⟨valid,r,n,proof⟩ := checks p member e
  refine ⟨r,n,?_,proof⟩
  rw [evaluate,ite_eq_left valid]
  exact proof.2.2.1.replay proof.2.1

end JsProof.Test262.ForOf.Resize
