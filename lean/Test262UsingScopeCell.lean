import Test262LexicalInitScenario
import ObjectResourceUse
import ObjectResourceSuspend
import Test262GeneratorMetaRealm

/-!
The same TDZ rule applies to a use in a preceding statement, an initializer and a call through a retained closure. A failed initializer never reaches registration. The closure is caught before the null initializer; its lexical binding then becomes readable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open LexicalInit (Site SiteKind Chain reserve initialized lookup install)

inductive Probe where
  | earlier
  | self
  | captured
  | simple (undefined : Bool)
  deriving DecidableEq, Lean.ToExpr

structure Program where
  shell : SiteKind
  harness : Bool
  awaited : Bool
  probe : Probe
  deriving Lean.ToExpr

def Probe.early : Probe → Bool
  | .simple _ => false
  | _ => true

def Probe.abrupt : Probe → Bool
  | .earlier | .self => true
  | _ => false

def Probe.value : Probe → V
  | .simple true => .undef
  | _ => .primitive .null

def Probe.use : Probe → LexicalInit.Use
  | .earlier => .prior
  | .captured => .closure .getter
  | _ => .initializer

def Program.inner (p : Program) : LexicalInit.Program := ⟨p.shell,true,p.probe.use⟩
def Program.hint (p : Program) : Resources.Kind := if p.awaited then .async else .sync
def Program.waits (p : Program) := p.awaited && !p.probe.abrupt
def Program.legal (p : Program) : Bool :=
  decide (p.shell ≠ .script) &&
    (if p.harness then decide (p.shell = .procedure) else !p.awaited)

def Program.before (p : Program) (strict : Bool) (i : Site) (parent : Chain)
    (s : LexicalInit.Store) : Option (Option LexicalInit.Fault × LexicalInit.Store) := do
  if p.probe.early then
    let (.error err,t) ← LexicalInit.attempt p.inner strict i parent s | none
    return (some err,t)
  else return (none,reserve i true s)

theorem Program.timing (p : Program) (strict : Bool) (i : Site) (parent : Chain)
    (s : LexicalInit.Store) :
    p.before strict i parent s =
      some ((if p.probe.early then some (.temporal i) else none),reserve i true s) := by
  unfold before
  rw [LexicalInit.attempted]
  cases p.probe.early <;> rfl

def Program.result (p : Program) (i : Site) (s : LexicalInit.Store) : LexicalInit.Store :=
  let t := reserve i true s
  if p.probe.abrupt then t else initialized i true p.probe.value t

structure Scoped (p : Program) (strict annex : Bool) (i : Site) (parent : Chain)
    (s : LexicalInit.Store) : Prop where
  captured : LexicalInit.publish p.inner strict annex =
    some (LexicalInit.visible p.inner strict annex)
  timing : p.before strict i parent s =
    some ((if p.probe.early then some (.temporal i) else none),reserve i true s)
  failed : p.probe.abrupt = true →
    LexicalInit.lookup i (p.result i s) = some ⟨true,.tdz⟩
  installed : p.probe.abrupt = false →
    install i p.probe.value (reserve i true s) = some (p.result i s) ∧
    install i .undef (p.result i s) = none ∧
    ∀ d, LexicalInit.access strict (LexicalInit.through d (LexicalInit.env p.inner i parent))
      .read (p.result i s) = some (.ok p.probe.value,p.result i s)
  preserved : ∀ j, i ≠ j → LexicalInit.lookup j (p.result i s) = LexicalInit.lookup j s

theorem scoped_cell (p : Program) (strict annex : Bool) (i : Site) (parent : Chain)
    (s : LexicalInit.Store) : Scoped p strict annex i parent s := by
  refine ⟨LexicalInit.publication ..,p.timing ..,?_,?_,?_⟩
  · intro h
    rw [Program.result,h]
    exact LexicalInit.reserved ..
  · intro h
    have eq : p.result i s = initialized i true p.probe.value (reserve i true s) := by
      rw [Program.result,h]
      rfl
    rw [eq]
    have once := LexicalInit.once i true p.probe.value .undef s
    exact ⟨once.1,once.2,fun d =>
      LexicalInit.ready (LexicalInit.found d i true parent) (LexicalInit.own ..) _⟩
  · intro j ne
    unfold Program.result
    cases p.probe.abrupt
    · exact LexicalInit.outer_unchanged ne _ _ _
    · exact LexicalInit.other (Ne.symm ne) _ _

/-- The only values reaching registration here are null and undefined.
All lookup hooks and all entry heaps are quantified, so neither the
protocol getter nor the body of a disposer can run. -/
def records (p : Program) {S : Type} (ops : Resources.Lookup S) (h : Resources.State S) :
    Option (List Resources.Entry × Resources.State S) := do
  if p.probe.abrupt then return ([],h)
  let (.normal entry,t) ← Resources.select ops p.hint p.probe.value h | none
  return (entry.toList,t)

theorem registered (p : Program) {S : Type} (ops : Resources.Lookup S) (h : Resources.State S) :
    records p ops h = some ((if p.waits then [.awaitOnly] else []),h) := by
  cases p with
  | mk _ _ a k =>
    cases a <;> cases k <;> try rfl
    all_goals rename_i u; cases u <;> rfl

def Closes (waits : Bool) (es : List Resources.Entry) (r : Resources.Pending V) : Prop :=
  if waits then
    ∃ c, Resources.next ⟨es,r,false,false⟩ = .wait c ∧
      c.hasAwaited = true ∧ Resources.next c = .done r
  else Resources.next ⟨es,r,false,false⟩ = .done r

theorem disposed (p : Program) {S : Type} (ops : Resources.Lookup S) (h : Resources.State S)
    (r : Resources.Pending V) :
    ∃ es, records p ops h = some (es,h) ∧ Closes p.waits es r := by
  refine ⟨_,registered p ops h,?_⟩
  cases p.waits
  · exact Resources.no_await r
  · exact ⟨_,(Resources.exactly_one 0 r).1,rfl,(Resources.exactly_one 0 r).2⟩

end JsProof.Test262.UsingScope
