import Test262IntlConstructionSyntax
import Test262IntlConstructionRealm
import Test262Reflexivity

/-!
A three-component path cannot be shortened to Intl when the descriptor evaluates the prototype explicitly. Resolve both constructor occurrences, read the current prototype and run the existing non-configurable propertyHelper probe. The reference survives both mutations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPrototypeData
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntlConstruction (bound selected Selected initial ctor proto access)
open Objects.Intl (Service)
abbrev Tokens := Runtime.Tokens
def lexAll := IntlConstruction.lexAll

structure Program where
  owner : Service
  expected : Service
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← IntlConstruction.Read.service
    (← PromiseMethod.take [.word "verifyProperty",.lp] ts)
  let (expected,t) ← IntlConstruction.Read.service (← PromiseMethod.take
    [.comma,.str (GeneratorMeta.ascii "prototype"),.comma,.lc,.word "value",.colon] t)
  let t ← PromiseMethod.take [.dot,.word "prototype",.comma,.word "writable",.colon,
    .word "false",.comma,.word "enumerable",.colon,.word "false",.comma,
    .word "configurable",.colon,.word "false"] t
  let [] ← PromiseMethod.take [.rc,.rp,.semi] ((PromiseMethod.take [.comma] t).getD t) | none
  return ⟨x,expected⟩

def verify (p : Program) :=
  decide (p.owner = p.expected) && bound p.owner (initial p.owner)

def site (s : Service) := IntlSurface.Site.prototype s.name

structure Passed (p : Program) : Prop where
  owner : Selected p.owner (initial p.owner)
  same : p.owner = p.expected
  value : access (initial p.owner) ctor (key "prototype") (.object proto)
  verified : ∀ call, DataProbe.Outcome ((site p.owner).slot proto) call
    (initial p.owner) ctor (initial p.owner)

theorem frozen (s : Service) (call : Calls Unit) :
    DataProbe.Outcome ((site s).slot proto) call (initial s) ctor (initial s) := by
  let o := IntlConstruction.constructor s
  have node : (initial s).node ctor = some o := rfl
  have own : o.own ((site s).slot proto).key = some ((site s).slot proto).descriptor := rfl
  obtain ⟨t,done,back,_⟩ := DataProbe.executes ((site s).slot proto) call node own
    (fun _ => rfl) (IntlSurface.different (site s) proto)
  change t = initial s at back
  exact back ▸ done

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  have chosen := selected ok.2
  exact ⟨chosen,of_decide_eq_true ok.1,chosen.prototype,frozen p.owner⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩

end JsProof.Test262.IntlPrototypeData
