import TestNegativeResourceRead
import Test262EvalErrorsRules
import Test262GeneratorMetaRealm

/-!
PerformEval parses the argument as Script even inside an async function. Decode the string, require a complete ASCII tokenization, and distinguish a forbidden Script declaration from the tighter Await grammar. Neither a parse failure nor a partial match is an early-error witness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingEval
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Negative
open Negative.ResourceErrors (Claim declaration Permitted)

structure Program where
  async : Bool
  source : Text
  deriving Repr, Lean.ToExpr

def Program.inner (p : Program) : EvalErrors.Program := ⟨false,false,p.source,none⟩

def shape : Bool → Bindings.Tokens → Bool
  | false,[.word u,.word x,.mark '=',.word v,.mark ';'] =>
      u.raw "using" && x.raw "x" && v.raw "null"
  | true,[.word a,.word u,.word x,.mark '=',.word v,.mark ';'] =>
      a.raw "await" && u.raw "using" && x.raw "x" && v.raw "null"
  | _,_ => false

def aligned : Bool → ResourceErrors.Head → Bool
  | true,.awaited a u => a.raw "await" && u.raw "using"
  | false,.ordinary u => u.raw "using"
  | _,_ => false

def project (p : Program) : Option Claim := do
  let ts ← EvalErrors.Inner.scan p.inner
  guard (shape p.async ts)
  let (claim,tail) ← declaration ⟨.script,false,true⟩ p.inner.input
  guard (Header.trim tail).isEmpty
  guard (aligned p.async claim.head)
  return claim

structure Forbidden (p : Program) (claim : Claim) : Prop where
  covered : ∃ ts, EvalErrors.Tokenized p.inner ts ∧ shape p.async ts = true
  source : ∃ after rest, ResourceErrors.head p.inner.input = some (claim.head,after) ∧
    Scopes.lineBreak after = false ∧ ResourceErrors.items 16 after = some (claim.items,rest) ∧
    Header.trim rest = []
  site : claim.context.site = .script
  goal : claim.context.asynchronous = false
  introducer : aligned p.async claim.head = true
  excluded : ∀ strict, ¬ Permitted (p.inner.caller strict) claim

theorem forbidden {p q} (ok : project p = some q) : Forbidden p q := by
  obtain ⟨ts,scan,rest⟩ := unpack ok
  obtain ⟨_,exactShape,rest⟩ := unpack rest
  obtain ⟨⟨c,tail⟩,source,rest⟩ := unpack rest
  obtain ⟨_,trim,rest⟩ := unpack rest
  obtain ⟨_,intro,last⟩ := unpack rest
  cases last
  obtain ⟨after,ctx,head,tight,parts⟩ := ResourceErrors.declaration_parts source
  have location := congrArg ResourceErrors.Context.site ctx
  exact ⟨⟨ts,EvalErrors.tokenized_iff.mp scan,guarded exactShape⟩,
    ⟨after,tail,head,tight,parts,List.isEmpty_iff.mp (guarded trim)⟩,
    location,congrArg ResourceErrors.Context.asynchronous ctx,guarded intro,
    fun _ allowed => allowed.forbidden_locations.1 location⟩

theorem await_capability {a u : Names.Spelled} :
    ¬ ResourceErrors.Introducer false (.awaited a u) := by
  intro bad
  cases bad

theorem Forbidden.awaited {p q} (bad : Forbidden p q) (a : p.async = true) :
    ¬ ResourceErrors.Introducer q.context.asynchronous q.head := by
  rw [bad.goal]
  have same := bad.introducer
  rw [a] at same
  cases e : q.head with
  | ordinary u => rw [e] at same; cases same
  | awaited => exact await_capability

end JsProof.Test262.UsingEval
