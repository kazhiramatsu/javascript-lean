import JModelArrayCapturePrepare

/-! An unexpected abrupt completion cannot supply evidence for the
normal continuation. No claim from the assertion list enters the call. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.SpeciesCaptureVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence require require_iff)
open Test262.SpeciesCaptures (Realm V Entry slots Operation)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)
open Test262.SpeciesScripts (initial)
variable {p : SpeciesCaptures.Program} {plan : SpeciesCaptures.Plan}
  {h t u : Realm} {n fn self : Nat}

open Test262.SpeciesScripts.SpeciesFlow (save)

def publishResult (p : SpeciesCaptures.Program) : Objects.Completion V → Code Unit
  | .normal (.object i) =>
    match p.code.globals with
    | none => .done ()
    | some g => save false g.result (.object i)
  | _ => .blocked "missing array method result"

theorem output_iff {out : Objects.Completion V} :
    Runs machine (publishResult p out) h () t ↔
    ∃ i, out = .normal (.object i) ∧ SpeciesCaptures.output p h i = some t := by
  constructor
  · intro done
    cases out with
    | normal v =>
      cases v with
      | object i =>
        refine ⟨i,rfl,?_⟩
        rw [publishResult] at done
        rw [SpeciesCaptures.output]
        cases kind : p.code.globals with
        | none => rw [kind] at done;cases done;rfl
        | some g => rw [kind] at done;exact save_iff.mp done
      | _ => cases done
    | _ => cases done
  · rintro ⟨i,rfl,bound⟩
    rw [publishResult]
    rw [SpeciesCaptures.output] at bound
    cases g : p.code.globals with
    | none => rw [g] at bound;cases bound;exact .done
    | some _ => rw [g] at bound;exact save_iff.mpr bound

def call (p : SpeciesCaptures.Program) : Code Unit :=
  (prepare p).bind fun plan => (applyMethod plan).bind (publishResult p)

theorem call_iff : Runs machine (call p) initial () t ↔ SpeciesCaptures.Returns p t := by
  rw [call,Runs.bind_iff]
  constructor
  · rintro ⟨plan,h,entry,rest⟩
    obtain ⟨out,u,invoked,done⟩ := Runs.bind_iff.mp rest
    obtain ⟨id,rfl,bound⟩ := output_iff.mp done
    exact ⟨_,_,_,_,prepared.mp entry,applied.mp invoked,bound⟩
  · rintro ⟨plan,h,i,u,entry,invoked,bound⟩
    exact ⟨_,_,prepared.mpr entry,Runs.bind_iff.mpr
      ⟨_,_,applied.mpr invoked,output_iff.mpr ⟨i,rfl,bound⟩⟩⟩

theorem independent (p : SpeciesCaptures.Program) (claims : SpeciesCaptures.Claims) :
    call {p with claims := claims} = call p := rfl

end JsProof.JSCert.Registered.SpeciesCaptureVM
