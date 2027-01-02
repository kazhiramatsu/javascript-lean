import FlowSineClosureRun

/-!
These assertions test name visibility. They do not prescribe a host
approximation for sine. Retain the universal quantifier over the model's
implementations and expose each resulting global object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.SineClosureComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object ObjectId Heap)
open GeneratorMeta (V key ascii)
open Values (Number Text)
open FunctionNewComposition (ordinary ordinary_eq)
open SineClosure (Approx Sample Computes sine wrap wrapper factory returned callback
  allocate builtins delta half difference global visible)
open Compound.BinaryArithmetic (sum quotient)
variable {strict wrapped : Bool} {impl : Approx} {x : Number} {s : Sample}
  {t : Object} {p : SineClosure.Program} {out : SineClosure.Result}

open SineClosure (lex parse check)

def Observed (strict : Bool) (p : SineClosure.Program) :=
  ∀ impl : Approx, ∃ out, Trace (run impl strict) (global .undef) out out.after ∧ out.observed = p

theorem observed_iff : Observed strict p ↔ SineClosure.Observed strict p := by
  constructor
  · intro observed impl
    obtain ⟨out,ok,same⟩ := observed impl
    exact ⟨out,(run_iff.mp ok).1,same⟩
  · intro observed impl
    obtain ⟨out,ok,same⟩ := observed impl
    exact ⟨out,run_iff.mpr ⟨ok,rfl⟩,same⟩

theorem check_iff (strict) : check p = true ↔ Observed strict p :=
  (SineClosure.check_iff strict).trans observed_iff.symm

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed strict p

theorem pass_iff {strict src} : Pass strict src ↔ SineClosure.Pass strict src := by
  constructor
  · rintro ⟨ts,p,read,parsed,yes⟩; exact ⟨ts,p,read,parsed,observed_iff.mp yes⟩
  · rintro ⟨ts,p,read,parsed,yes⟩; exact ⟨ts,p,read,parsed,observed_iff.mpr yes⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff strict).mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  SineClosure.replay (pass_iff.mp ok)

theorem Pass.result {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ SineClosure.Read.script ts = some (p,[]) ∧
      ∀ impl, ∃ out t, Trace (run impl strict) (global .undef) out t ∧ out.observed = p ∧
        Computes impl half out.sample ∧
        t.own (key "__val") = some (.data (wrap out.sample.result) true true false) ∧
        t.own (key "sinx") = none ∧ t.own (key "derivative") = none := by
  obtain ⟨ts,p,read,parsed,ok⟩ := ok
  refine ⟨ts,p,read,SineClosure.parse_iff.mp parsed,?_⟩
  intro impl
  obtain ⟨out,ran,same⟩ := ok impl
  obtain ⟨computed,_,value,privateName,factoryName,_⟩ := SineClosure.scope (run_iff.mp ran).1
  exact ⟨out,_,ran,same,computed,value,privateName,factoryName⟩

end JsProof.Test262.SineClosureComposition
