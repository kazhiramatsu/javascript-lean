import Test262RegExpStatementEntry

/-! Evaluate the second statement through the intrinsic RegExp literal
operation. Its nonempty result replaces the value of a preceding
labelled statement and any value from a strict-mode directive. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpStatement
open Objects
open RegExpModifier (Source createRx Entered entered initial)
open StringScripts (World)
open StringFlags (Realm)
open BlockAbrupt (follow present_wins)

structure Program where
  first : Form
  pattern : RegExpFault.Input
  deriving Lean.ToExpr

def Program.literal (p : Program) : Source := ⟨p.pattern,false⟩

def expression (p : Program) : Act := fun h => do
  let (_,i,r) ← createRx ⟨h,{}⟩ p.literal
  return (.normal (some (.object i)),r.heap)

def program (p : Program) := follow (lead p.first) (expression p)

def scriptBody (strict : Bool) (p : Program) :=
  follow (follow (directive strict) (lead p.first)) (expression p)

def run (h : World) (p : Program) : Option (ObjectId × Realm) := do
  let u ← prepare h p.first
  let (_,i,r) ← createRx ⟨state u p.first,{}⟩ p.literal
  return (i,r)

def Evaluated (h : World) (p : Program) (i : ObjectId) (r : Realm) :=
  ∃ u q, Prepared h p.first u ∧ Entered ⟨state u p.first,{}⟩ p.literal q i r ∧
    program p u = some (.normal (some (.object i)),r.heap) ∧
    ∀ strict, scriptBody strict p u = some (.normal (some (.object i)),r.heap)

theorem evaluated (ok : run h p = some (i,r)) : Evaluated h p i r := by
  obtain ⟨u,setup,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨q,j,t⟩,created,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  have rx : expression p (state u p.first) = some (.normal (some (.object i)),r.heap) := by
    rw [expression,created];rfl
  refine ⟨u,q,prepared setup,entered created,present_wins (leading p.first u) rx,?_⟩
  intro strict
  have first : ∃ v, follow (directive strict) (lead p.first) u =
      some (.normal v,state u p.first) := by
    cases strict <;> cases p <;> rename_i first pat <;> cases first <;> exact ⟨_,rfl⟩
  obtain ⟨_,prior⟩ := first
  exact present_wins prior rx

theorem fresh_literal (ev : Evaluated h p i r) :
    r.heap.node i = some StringFlags.literal ∧
    StringFlags.original r.scope i = some p.pattern.code := by
  obtain ⟨_,_,_,rx,_⟩ := ev
  have decoded := rx.initialized
  obtain ⟨_,_,_,_,_,pattern,_⟩ := decoded
  exact ⟨rx.receiver,rx.flags.trans (congrArg some pattern.flags)⟩

theorem no_scalar (ev : Evaluated h p i r) (d : Values.Datum) :
    ∃ u, Prepared h p.first u ∧ ∀ t,
      program p u ≠ some (.normal (some (.primitive d)),t) := by
  obtain ⟨u,_,setup,_,done,_⟩ := ev
  refine ⟨u,setup,fun _ other => ?_⟩
  rw [done] at other
  cases other

def check (p : Program) := (run initial.heap p).isSome
def Verified (p : Program) := ∃ i r, Evaluated initial.heap p i r

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run initial.heap p with
  | none => rw [hit] at ok;cases ok
  | some pair =>
    obtain ⟨i,r⟩ := pair
    exact ⟨i,r,evaluated hit⟩

end JsProof.Test262.RegExpStatement
