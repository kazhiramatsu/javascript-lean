import Test262UsingScopeJobs
import Test262UsingScopeRead
import Test262CompletionsValue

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

/-- Resource declarations on their own contribute Empty. A successful
assertion or a call without an explicit result contributes undefined.
The block containing a captured function evaluates the assertion before
the empty declaration. No callback return escapes through asyncTest. -/
def Program.bodyResult (p : Program) : Completions.Completion :=
  if p.harness then Completions.undefined else
  match p.probe with
  | .self | .earlier => Completions.undefined
  | .captured =>
    let block := Completions.append
      (Completions.append Completions.empty Completions.undefined) Completions.empty
    if p.shell = .block then block else Completions.undefined
  | .simple _ => if p.shell = .block then Completions.empty else Completions.undefined

def directive (strict : Bool) : Completions.Completion :=
  if strict then Completions.returned (.text (GeneratorMeta.ascii "use strict"))
  else Completions.empty

def Program.retains (p : Program) : Bool :=
  !p.harness && decide (p.shell = .block) && !p.probe.early

def Program.scriptValue (p : Program) (strict : Bool) : V :=
  .primitive (Completions.append (directive strict) p.bodyResult).asValue.datum

theorem Program.propagation (p : Program) (prior : Completions.Completion)
    (normal : prior.kind = .normal) :
    Completions.append prior p.bodyResult =
      if p.retains then prior else Completions.undefined := by
  have shape : p.bodyResult =
      (if p.retains then Completions.empty else Completions.undefined) := by
    cases p with
    | mk shell a _ probe => cases shell <;> cases a <;> cases probe <;> rfl
  rw [shape]
  cases p.retains
  · exact Completions.append_undefined prior normal
  · exact Completions.append_empty prior

theorem Program.finalValue (p : Program) (strict : Bool) :
    p.scriptValue strict = if strict && p.retains then str "use strict" else .undef := by
  have normal : (directive strict).kind = .normal := by cases strict <;> rfl
  rw [Program.scriptValue,p.propagation _ normal]
  cases strict <;> cases p.retains <;> rfl

structure StatementResult (p : Program) : Prop where
  source : lexAll (script true "") =
    .ok [⟨.str (GeneratorMeta.ascii "use strict"),false⟩,⟨.semi,false⟩]
  propagation : ∀ prior : Completions.Completion, prior.kind = .normal →
    Completions.append prior p.bodyResult =
      if p.retains then prior else Completions.undefined
  finalValue : ∀ strict, p.scriptValue strict =
    if strict && p.retains then str "use strict" else .undef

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
  completion : StatementResult p

theorem verified {helpers : Bool} {p : Program} (ok : verify helpers p = true) :
    Passed helpers p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.1.2,scoped_cell p,right_realm p,
    ResourceStack.load_iff.mp (by kernel_rfl),fun _ => rfl,fun {_} => disposed p,
    reported ok.2,⟨by kernel_rfl,p.propagation,p.finalValue⟩⟩


def Pass (helpers : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {helpers : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify helpers p = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.UsingScope
