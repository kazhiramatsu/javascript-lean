import Test262StringTrimCoercion

/-! Build the local receiver before resolving trim.call, then read
the receiver's coercion hooks and execute trim exactly once. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringTrimTypes
open Objects
open Objects.Strings.Trimming (strip)
open Values (Text)
open StringScripts (World getter)

structure Program where
  source : Source
  expected : Text
  deriving Lean.ToExpr

def observe (p : Program) (i : ObjectId) (h : World) : Option World := do
  let u ← StringTrim.loan h
  let (s,t) ← StringTrim.dispatch (ops p.source i) u i p.source.method
  guard (Harness.same (.text (strip .both s)) (.text p.expected))
  return t

def Observed (p : Program) (i : ObjectId) (h t : World) :=
  ∃ u s a b, StringTrim.Loan h u ∧
    Get getter u i StringScripts.primitiveKey (.object i) 3 (.normal .undef,a) ∧
    Get getter a i Conversion.toStringKey (.object i) 3 (.normal (.object p.source.method),b) ∧
    Called p.source b i s t ∧ StringTrim.Trimmed (ops p.source i) u (.object i) p.expected t

theorem observed (ok : observe p i h = some t) : Observed p i h t := by
  obtain ⟨u,borrowed,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨s,w⟩,run,last⟩ := Assign.bind_some_iff.mp rest
  dsimp only at last
  cases eq : Harness.same (.text (strip .both s)) (.text p.expected) <;> rw [eq] at last <;>
    cases last
  have invoked := StringTrim.dispatched run
  obtain ⟨a,b,first,second,body⟩ := called invoked
  exact ⟨u,s,a,b,StringTrim.loaned borrowed,first,second,body,invoked.trimmed eq⟩

def run (strict : Bool) (p : Program) :=
  let pair := build strict p.source
  observe p pair.1 pair.2

def check (p : Program) := (run false p).isSome && (run true p).isSome

def Verified (p : Program) := ∀ strict, ∃ i h t, Built strict p.source i h ∧ Observed p i h t

theorem verified (ok : check p = true) : Verified p := by
  intro strict
  have ran : (run strict p).isSome = true := by
    cases strict
    · exact ((Bool.and_eq_true ..).mp ok).1
    · exact ((Bool.and_eq_true ..).mp ok).2
  cases hit : run strict p with
  | none => rw [hit] at ran;cases ran
  | some t =>
    let pair := build strict p.source
    exact ⟨pair.1,pair.2,t,built rfl,observed hit⟩

end JsProof.Test262.StringTrimTypes
