import Test262ModulePayloadRun

/-!
Import Text and Import Bytes. A typed request must consume exactly the
data supplied for its URL. The namespace and the named default import
resolve to the same synthetic export. Only a complete observation of
the requested kind can pass.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.ModulePayload
open Modules (File)

def check (k : Kind) (files : List File) : Bool :=
  match Read.decode k files with
  | none => false
  | some p =>
    decide (Modules.fileFormat p.root = some .javascript) &&
    decide (p.root ≠ p.owner) &&
    decide (p.input.kind = k) &&
    Modules.admissible p.record &&
    decide (Modules.link p.database p.root = some .ready) &&
    decide (ModuleLive.resolve p.database p.owner "default" = some p.target) &&
    observes p.input p.entry.checks

structure Verified (k : Kind) (files : List File) (p : Program) : Prop where
  parsed : Read.Reads k files p
  root : Modules.fileFormat p.root = some .javascript
  independent : p.entryKey ≠ p.dataKey
  distinctNames : p.root ≠ p.owner
  typeTag : p.input.kind = k
  valid : Modules.admissible p.record = true
  linked : Modules.Links p.database p.root .ready
  bound : Modules.Resolves p.database p.goal p.target
  result : Observed p.input p.entry.checks

def Pass (k : Kind) (files : List File) := ∃ p, Verified k files p

theorem sound {k files} (h : check k files = true) : Pass k files := by
  cases parsed : Read.decode k files with
  | none => rw [check,parsed] at h; contradiction
  | some p =>
    simp only [check,parsed,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := h
    exact ⟨p,Read.decoded parsed,a,separate p,b,c,d,Modules.link_sound e,
      Modules.resolve_sound f,observed g⟩

theorem Pass.same_url {k f} (ok : Pass k [f]) :
    k = .text ∧ ∃ p, Verified k [f] p ∧ p.entry.target = f.name ∧
      p.input = Input.text f.source ∧ p.entryKey ≠ p.dataKey := by
  obtain ⟨p,verified⟩ := ok
  obtain ⟨tag,hit,input⟩ := verified.parsed.self
  exact ⟨tag,p,verified,hit,input,verified.independent⟩

theorem Verified.bytes {files p xs c} (ok : Verified .bytes files p)
    (input : p.input = .bytes xs) (checks : p.entry.checks = .bytes c) :
    Examined c xs ∧ c.contents = xs.map UInt8.toNat ∧
      ∀ r, Objects.ImmutableBuffer.operate (block xs) r = .typeError (block xs) := by
  have done := ok.result
  rw [input,checks] at done
  cases done with
  | bytes tested => exact ⟨tested,tested.contents.symm,Objects.ImmutableBuffer.rejected_iff.mpr rfl⟩

end JsProof.Test262.ModulePayload
