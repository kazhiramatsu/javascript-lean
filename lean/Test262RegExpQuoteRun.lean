import Test262RegExpQuoteTest

/-! A checked concrete spelling supplies a witness. The theorem also
applies to every admitted parser and source renderer, including those
choosing other equivalent spellings. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpQuote
open Objects
open Values (Text)
open RegExpNameCreate (Source)
open RegExpQuotation (Admitted Same)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open StringScripts (World getter)
open RegExpCore (Code)

def layout (p : Code) : RegExpNames.Program :=
  ⟨.empty,List.replicate p.captures none,p.global,false⟩

def family : Family Code := ⟨compile,layout⟩

structure Program where
  name : String
  input : Source
  rows : List Row
  deriving Lean.ToExpr

def execute (a : Program) : Option World := do
  let h ← GlobalVar.introduce globalId initial (key a.name)
  let (p,t) ← origin family a.input h
  if witness (original a.input) p then
    let (i,b) := t.allocate StringFlags.literal
    let v ← GlobalVar.place globalId b (key a.name) (.object i)
    run a.name p i v a.rows
  else none

def check (a : Program) := (execute a).isSome

def Verified (a : Program) :=
  ∃ h p t v u,
    (∀ strict, GlobalVar.Introduced globalId strict initial (key a.name) h) ∧
    Origin family a.input h p t ∧ Admitted Same reference (original a.input) p p ∧
    (∀ strict, GlobalVar.Placed globalId getter strict (t.allocate StringFlags.literal).2
      (key a.name) (.object t.nodes.length) v) ∧
    ∀ m q, Admitted Same m (original a.input) p q →
      Evaluated family m (original a.input) q t ∧ Tests a.name q t.nodes.length v a.rows u

theorem completed (ok : execute a = some u) : Verified a := by
  obtain ⟨h,decl,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨p,t⟩,made,rest⟩ := Assign.bind_some_iff.mp rest
  dsimp only at rest
  split at rest
  next matchCode =>
    obtain ⟨v,update,ran⟩ := Assign.bind_some_iff.mp rest
    exact ⟨h,p,t,v,u,GlobalVar.introduced decl,formed made,example_exists matchCode,
      GlobalVar.placed getter update,fun _ _ admitted =>
        ⟨evaluated (formed made) admitted,tests ran admitted.agrees⟩⟩
  next => cases rest

theorem verified (ok : check a = true) : Verified a := by
  unfold check at ok
  cases run : execute a with
  | none => rw [run] at ok;cases ok
  | some => exact completed run

end JsProof.Test262.RegExpQuote
