import Test262AsyncDisposeObserve

/-!
Only the pristine explicit-resource-management realm is modeled.
A successful Script is bound to the selected helper, both prototype
reads, the well-known symbol, and the exact intrinsic object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncDispose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open GeneratorMeta (Probe ascii)
open ArrayCallback (argumentRecord argument_length indexValue)

def Located :=
  Found (realm true) 0 (key "prototype") (.object 8) ∧
  Lineage.direct (realm true) 8 = some (.normal (.object 2),realm true) ∧
  Lineage.direct (realm true) 2 = some (.normal (.object shared),realm true) ∧
  Found (realm true) symbols (key "asyncDispose") (.symbol 14) ∧
  Found (realm true) shared token (.object disposeFn)

theorem located : Located :=
  let c := chain true
  ⟨c.1,c.2.1,c.2.2.1,found rfl,found rfl⟩

def verify (profile : Profile) (p : Program) :=
  decide (p.profile = profile) && check p

def Passed (profile : Profile) (p : Program) :=
  p.profile = profile ∧ Located ∧ Checked p

theorem sound {profile p} (ok : verify profile p = true) : Passed profile p := by
  obtain ⟨same,done⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨of_decide_eq_true same,located,checked done⟩

def Pass (profile : Profile) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed profile p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {profile : Profile}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify profile p = true) (mode : Bool) : Pass profile mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,sound yes⟩

end JsProof.Test262.AsyncDispose
