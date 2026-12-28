import Test262CallCaptureProbe

/-!
The fast check uses the proven observations. It agrees with both real calls after the captured activation returned, including both SameValue comparisons and the callable closure stored in the destination property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallCapture
open Values (Text)
open GeneratorMeta (V key ascii num unpack repack)
open Objects.Compound
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)
open EvalCells (Scope Store root top readValue read_iff_value)

def check (p : Program) :=
  Properties.same (observed p).1 p.first.value && Properties.same (observed p).2 p.second.value

def Effects (strict : Bool) (p : Program) :=
  let t := run strict p.named p.outer p.inner
  t.enclosed.Invoked t.store p.inner.value ∧
    t.enclosed.capture = activation strict 1 (extent p.named) ∧
    t.store.script.globals.own (key (destination p.named p.inner)) =
      some (.data (.object t.enclosed.id) true true false) ∧
    pair strict p = some (p.first.value,p.second.value)

theorem check_iff (strict : Bool) (p : Program) : check p = true ↔ Effects strict p := by
  rw [check,Bool.and_eq_true,Properties.same_iff,Properties.same_iff]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨decl,_,capture⟩ := installed strict p.named p.outer p.inner
    exact ⟨bodyProbe strict p.named p.outer p.inner,capture,decl,
      (pair_eq strict p).trans (congrArg some (Prod.ext a b))⟩
  · rintro ⟨_,_,_,ok⟩
    have hit := Option.some.inj ((pair_eq strict p).symm.trans ok)
    exact ⟨congrArg Prod.fst hit,congrArg Prod.snd hit⟩

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Effects strict p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff strict p).mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,lexed,parsed,yes⟩ := ok
  exact ⟨ts,p,lexed,parsed,(check_iff strict p).mpr yes⟩

end JsProof.Test262.CallCapture
