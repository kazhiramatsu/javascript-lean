import Test262DerivedReturnRead
import Test262DerivedReturnCalls
import Test262DerivedThisAccess

/-!
Validate each read at its observation point and each abrupt completion against the source. The Script mode does not change the strictness of any constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DerivedReturn
open JsProof.Objects
open GeneratorMeta (V key num)
open FunctionNew (Store deny)
open TargetSuper (Why fresh origin Build)
open TopLevel (varProperty)
open CallTarget (global root initial read)
open JsProof.Values (Number)
open GeneratorMeta (flag hidden fn)
open TargetSuper (build args Ran value)
open FunctionNew (noop)

open DerivedThis (asReference errors reference_iff)

def expected : Program :=
  ⟨asReference .uninitialized,false,3,1,false,asReference .duplicate,true,3,3⟩

def approved (p : Program) : Bool := decide (p = expected)

theorem approved_iff : approved p = true ↔ p = expected := decide_eq_true_iff

def Claims (p : Program) :=
  p.unbound = asReference .uninitialized ∧
  Get deny h2 13 property (.object 13) 1 (.normal (num p.baseValue),h2) ∧
  Get deny h3 15 property (.object 15) 1 (.normal p2m.sum,h3) ∧
  p.inside = ((make p2m).own absent).isSome ∧
  Get deny h4 15 property (.object 15) 1 (.normal (num p.subValue),h4) ∧
  p.outside = ((make p2m).own absent).isSome ∧
  p.duplicate = asReference .duplicate ∧
  localTrue.read (.script true) called = some (flag p.called) ∧
  Get deny h7 19 property (.object 19) 1 (.normal (num p.positive),h7) ∧
  Get deny h9 23 property (.object 23) 1 (.normal (num p.negative),h9)

theorem claims : Claims expected :=
  ⟨rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl,get_iff.mpr rfl,rfl,rfl,rfl,
    get_iff.mpr rfl,get_iff.mpr rfl⟩

def Observed (strict : Bool) (p : Program) :=
  approved p = true ∧ Claims p ∧ Setup strict ∧ Direct strict ∧
  Subclass strict ∧ Positive strict ∧ Early strict ∧ Calls strict ∧
    ∀ e, asReference e = true →
      (e = .duplicate ∨ e = .uninitialized) ∧
      Get deny errors.heap 8 (key "constructor") (.object 8) 2 (.normal (.object 7),errors.heap) ∧
      errors.instanceTest (.object 8) 7 = some true

theorem evaluated {p} (strict : Bool) (ok : approved p = true) : Observed strict p := by
  cases approved_iff.mp ok
  exact ⟨ok,claims,setup strict,direct strict,subclass strict,positive strict,early strict,
    calls strict,fun e => (reference_iff e).mp⟩


def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated strict ok⟩

theorem Pass.replay (ok : Pass strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    Destructuring.Scanned false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,scanned scan,parsed,run.1⟩

end JsProof.Test262.DerivedReturn
