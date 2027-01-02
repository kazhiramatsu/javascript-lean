import FlowClassRegExpCharacterMessage

/-! Allocation and all three calls share the same concrete realm. A
    source-level certificate suffices to reconstruct the actual fresh
    empty array without relying on an arbitrary allocation witness. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCharacterClasses.EscapeFlow
open Objects EscapedClasses
open Values (Text)
open RegExpFold (Alphabet)
open JsProof.RegExp.Property (Block text Succeeds)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (V Code)
open StringPatternValues (Table)
open StringPatternValues.ValueFlow (table table_iff)

def program (p : Program) := (begin p).bind (last p)

def Complete (p : Program) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) realm)
    (Flow.VM.start (.done ()) fresh.2)

theorem ran {p t} :
    Runs machine (program p) realm () t ↔ Verified p ∧ t = fresh.2 := by
  rw [program,Runs.bind_iff]
  constructor
  · rintro ⟨a,h,built,observed⟩
    obtain ⟨valid,alloc,quiet⟩ := began.mp built
    have proof : EmptyTest a h := by
      have pair := Option.some.inj (alloc.symm.trans made)
      have ok := fresh_valid
      rw [← pair] at ok
      exact ok
    obtain ⟨msg,n,rfl⟩ := (last_iff proof).mp observed
    exact ⟨⟨valid,_,_,proof.1,quiet,proof,n,msg,List.append_nil p.message⟩,
      congrArg Prod.snd (Option.some.inj (alloc.symm.trans made))⟩
  rintro ⟨⟨valid,_,_,_,_,_,n,msg,_⟩,rfl⟩
  exact ⟨_,_,began.mpr ⟨valid,made,iterated valid _ _⟩,
    (last_iff fresh_valid).mpr ⟨msg,n,rfl⟩⟩

theorem complete_iff {p} : Complete p ↔ Verified p := by
  rw [Complete,Flow.VM.execution_iff,ran,and_iff_left rfl]

end JsProof.Test262.RegExpCharacterClasses.EscapeFlow
