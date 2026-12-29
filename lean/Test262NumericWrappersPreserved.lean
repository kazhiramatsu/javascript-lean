import Test262NumericWrappersMethods

/-!
Every successful projected coercion preserves the heap. This is a
statement about the pristine wrapper operations, not a purity assertion
for arbitrary hooks. Newly constructed wrappers are retained in the
state carried into each subsequent assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericWrappers
open JsProof.Values JsProof.Objects
open NumericPrefix (V Op Policy Expected)
open BoxedBrand (Family World)

theorem read_clean (ok : methods.get h i k = some res) : res.2 = h := by
  obtain ⟨hit,_,eq⟩ := Assign.map_some ok
  subst res
  cases hit with
  | none => rfl
  | some found =>
    obtain ⟨_,d⟩ := found
    cases d with
    | data => rfl
    | accessor g => cases g <;> rfl

theorem call_clean (ok : methods.call h f this [] = some res) : res.2 = h := by
  obtain ⟨m,_,out⟩ := Assign.bind_some_iff.mp ok
  cases m with
  | base => cases out; rfl
  | numberString =>
    obtain ⟨_,_,final⟩ := Assign.bind_some_iff.mp out
    cases final
    rfl

theorem attempted (ok : Conversion.Attempts methods h i k res) : res.2 = h := by
  cases ok with
  | typeError hit | thrown hit | skipped hit _ => exact read_clean hit
  | called hit _ call => exact (call_clean call).trans (read_clean hit)

theorem finish_clean (a : Outcome BoxedBrand.State (Option V)) :
    (Conversion.finish a).2 = a.2 := by
  obtain ⟨c,t⟩ := a
  cases c with
  | normal v => cases v <;> rfl
  | _ => rfl

theorem ordinary (ok : Conversion.Ordinary methods h i hint out) : out.2 = h := by
  cases ok with
  | typeError got | thrown got | immediate got => exact attempted got
  | fallback first second => exact (finish_clean _).trans ((attempted second).trans (attempted first))

theorem converted (ok : Conversion.Exotic.Converts methods 0 h hint v out) : out.2 = h := by
  cases v with
  | primitive | symbol => cases ok;rfl
  | object i =>
    cases ok with
    | typeError hit | thrown hit | invalid hit _ _ => have same := read_clean hit; exact same
    | fallback hit _ next => exact (ordinary next).trans (read_clean hit)
    | called _ _ _ impossible => cases impossible

theorem clean {A : Type} {k : V → Option (Objects.Completion A)}
    {out : Outcome BoxedBrand.State A}
    (ok : Strings.Coerced ops h x hint k out) : out.2 = h := by
  cases ok with
  | typeError hit | thrown hit | value hit _ => have same := converted hit; exact same

theorem preserves (ok : NumericPrefix.Invoked ops p k h x r out) : out.2 = h := by
  cases ok with
  | denied hit | threw hit => have same := clean hit; exact same
  | resume hit more =>
    cases more with
    | floating => have same := clean hit; exact same
    | integer rad _ | denied rad | threw rad => exact (clean rad).trans (clean hit)

end JsProof.Test262.NumericWrappers
