import FlowErrorFamilyStep

/-!
Use the same sparse intrinsic realm and one of the plain, property,
or constructor helper environments. The common syntax excludes
mode-dependent assignment failures. The exact assertion count is a
consequence of successful VM execution, including the nonempty guard.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorFamilyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ErrorFamily (World Family Role Message Term Expect Helpers Command Event)
open GeneratorMeta (V key str flag fn link)
open Objects (ObjectId Descriptor Key)
open Values (Text)
variable {s t : World} {i : ObjectId} {x : String} {v : V} {m : Message}

open ErrorFamily (lexAll parse)
variable {p : ErrorFamily.Program} {helper : Helpers}

def Success (p : ErrorFamily.Program) (helper : Helpers) : Prop :=
  p.commands.any Command.observes = true ∧
  ∃ es final, Trace (run p.commands) {helpers := helper} es final

theorem success_iff : Success p helper ↔ p.Success helper := by
  constructor
  · rintro ⟨seen,_,_,path⟩
    exact ⟨seen,_,_,run_iff.mp path,count path⟩
  · rintro ⟨seen,_,_,ran,_⟩
    exact ⟨seen,_,_,run_iff.mpr ran⟩

theorem check_iff : p.check helper = true ↔ Success p helper :=
  ErrorFamily.check_iff.trans success_iff.symm

def Pass (helper : Helpers) (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ Success p helper

theorem pass_iff {strict src} : Pass helper strict src ↔ ErrorFamily.Pass helper strict src := by
  constructor
  · rintro ⟨_,_,input,parsed,path⟩; exact ⟨_,_,input,parsed,success_iff.mp path⟩
  · rintro ⟨_,_,input,parsed,ran⟩; exact ⟨_,_,input,parsed,success_iff.mpr ran⟩

theorem pass {raw header body : String} {ts : ErrorFamily.Tokens}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : p.check helper = true) (strict : Bool) : Pass helper strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass helper strict src) :
    ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ p.check helper = true := by
  obtain ⟨_,_,input,parsed,path⟩ := ok
  exact ⟨_,_,input,parsed,check_iff.mpr path⟩

end JsProof.Test262.ErrorFamilyComposition
