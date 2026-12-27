import Test262WithScopeTailStable

/-!
A single input Script certifies a deterministic execution up to the first
unsupported next-key request, then a successful observation for every
remaining enumeration allowed by the ordinary-object projection.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeTail
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open WithScope (Atom Stmt Program Cell Cells World Loop Machine Stack
  step strictEqual Condition Event Place Sink Right)
def Plan.Success (p : Plan) : Prop :=
  (∃ order, Schedule p.keys order) ∧
  ∀ order, Schedule p.keys order →
    Once order ∧ (∀ x, x ∈ order ↔ x ∈ p.cursor.pending ∧ x ≠ p.deleted) ∧
    ∃ writes, p.ctx.compile order = some writes ∧
      ∀ last, p.verdict writes (some last) = true

def Success (p : WithScope.Program) : Prop :=
  ∃ m, ∃ plan : Plan, p.initial = some m ∧ Reaches m plan.cursor.machine ∧
    step plan.cursor.machine = none ∧ prepare plan.cursor = some plan ∧ plan.Success

theorem checked {p : WithScope.Program} (ok : check p = true) : Success p := by
  obtain ⟨plan,picked,verified⟩ := any_iff.mp ok
  obtain ⟨m,initial,picked⟩ := unpack picked
  obtain ⟨c,hit,ready⟩ := unpack picked
  obtain ⟨reached,stopped⟩ := pause_exact hit
  obtain ⟨eq,original,_⟩ := prepared ready
  cases eq
  refine ⟨m,plan,initial,reached,stopped,ready,⟨_,original⟩,?_⟩
  intro order schedule
  exact ⟨schedule.unique,schedule.exactly,Plan.all_orders verified schedule⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith WithScope.lexAll strict effective ts ∧
    WithScope.parse ts = some p ∧ Success p

theorem pass {src header body : String} {ts : WithScope.Tokens} {p : WithScope.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : WithScope.lexAll body = .ok ts) (read : WithScope.parse ts = some p)
    (evaluated : check p = true) :
    Pass false (script false src) :=
  ⟨rfl,ts,p,lexedWith WithScope.lexAll bind comment lex false,read,checked evaluated⟩

theorem no_strict {effective} : ¬ Pass true effective := by
  intro h
  cases h.1
end JsProof.Test262.WithScopeTail
