import Test262UsingScopeJobs
import Test262UsingScopeRead

/-!
The same cell, registration and disposal laws hold in both Script modes. The harness flag controls the outer callback only. A failed initializer never installs even the await-only record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def verify (helpers : Bool) (p : Program) :=
  decide (p.harness = helpers) && p.legal && verifyJobs p

structure Passed (helpers : Bool) (p : Program) : Prop where
  outer : p.harness = helpers
  shape : p.legal = true
  cell : ∀ strict annex i parent s, Scoped p strict annex i parent s
  brand : SameRealm (realmAt p)
  undefined : ResourceStack.Reads .async start.world 2 "undefined" .undef
  fault : ∀ i, (LexicalInit.Fault.temporal i).kind = .reference
  close : ∀ {S} (ops : Resources.Lookup S) h r,
    ∃ es, records p ops h = some (es,h) ∧ Closes p.waits es r
  reaction : Reports p

theorem verified {helpers : Bool} {p : Program} (ok : verify helpers p = true) :
    Passed helpers p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.1.2,scoped_cell p,right_realm p,
    ResourceStack.load_iff.mp (by kernel_rfl),fun _ => rfl,fun {_} => disposed p,
    reported ok.2⟩


def Pass (helpers : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {helpers : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify helpers p = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.UsingScope
