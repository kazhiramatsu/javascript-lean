import Test262HarnessProbeState

/-!
Standalone helpers compare descriptor flags before the destructive trial.
Mismatch is a throwing result with the original store. A successful writable
trial includes readback and undo. Deletion is checked through the resulting
own property, independent of the Boolean returned by the internal operation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessProbe
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (lex Read)

def Attribute.observed (d : Descriptor) : Attribute → Bool
  | .writable => DescriptorScripts.isWritable d
  | .enumerable => d.enumerable
  | .configurable => d.configurable

def experiment (s : Frame) : Attribute → Option (Bool × Store)
  | .writable => DescriptorScripts.writeCheck s.h s.id s.name s.name true none
  | .enumerable => do return (← DescriptorScripts.enumerable s.h s.id s.name,s.h)
  | .configurable => DescriptorScripts.configurable s.h s.id s.name

inductive ResultKind where
  | mismatch | failedTrial | returned
  deriving DecidableEq

def probe (s : Frame) (a : Attribute) (expected : Bool) : Option (ResultKind × Store) := do
  let d ← s.own
  if a.observed d != expected then return (.mismatch,s.h)
  let (seen,t) ← experiment s a
  if seen != expected then return (.failedTrial,t)
  return (.returned,t)

theorem short_circuit {s : Frame} {d a expected} (own : s.own = some d)
    (wrong : Attribute.observed d a ≠ expected) :
    probe s a expected = some (.mismatch,s.h) := by
  unfold probe
  rw [own]
  cases h : a.observed d <;> cases expected <;> first
    | exact False.elim (wrong h)
    | change (if a.observed d != _ then _ else _) = _; rw [h]; rfl

theorem returned {s a expected h} (ok : probe s a expected = some (.returned,h)) :
    ∃ d, s.own = some d ∧ a.observed d = expected ∧ experiment s a = some (expected,h) := by
  unfold probe at ok
  obtain ⟨d,own,next⟩ := unpack ok
  split at next
  · cases next
  · rename_i matchFlag
    obtain ⟨⟨b,t⟩,attempt,last⟩ := unpack next
    change (if b != expected then some (ResultKind.failedTrial,t) else some (ResultKind.returned,t)) = some (ResultKind.returned,h) at last
    split at last
    · cases last
    · rename_i matchSeen
      cases last
      have eq : b = expected := by cases b <;> cases expected <;> first | rfl | cases matchSeen rfl
      subst b
      refine ⟨d,own,?_,attempt⟩
      cases test : a.observed d <;> cases expected <;> first
        | rfl
        | rw [test] at matchFlag; cases matchFlag rfl

theorem writable_readback {s expected h} (ok : probe s .writable expected = some (.returned,h)) :
    DescriptorScripts.Readback s.h s.id s.name s.name true none expected h := by
  obtain ⟨_,_,_,result⟩ := returned ok
  exact DescriptorScripts.readback_iff.mp result

theorem deleted {s h} (ok : probe s .configurable true = some (.returned,h)) :
    ∃ answer o, Test262.Properties.delete s.h s.id s.name = some (.normal answer,h) ∧
      h.node s.id = some o ∧ o.own s.name = none := by
  obtain ⟨_,_,_,hit⟩ := returned ok
  change DescriptorScripts.configurable s.h s.id s.name = _ at hit
  unfold DescriptorScripts.configurable at hit
  obtain ⟨⟨r,t⟩,del,rest⟩ := unpack hit
  cases r with
  | normal v =>
    obtain ⟨o,read,last⟩ := unpack rest
    cases e : o.own s.name with
    | none =>
      have eq := congrArg Prod.snd (Option.some.inj last)
      change t = h at eq
      subst t
      exact ⟨_,o,del,read,e⟩
    | some d =>
      have eq := congrArg Prod.fst (Option.some.inj last)
      change (o.own s.name).isNone = true at eq
      rw [e] at eq
      cases eq
  | _ => cases rest

end JsProof.Test262.HarnessProbe
