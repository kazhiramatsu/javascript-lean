import JModelArraySpeciesPrepare
import JModelArraySpeciesCallback
import JModelArraySpeciesEdit

/-! Bind the actual method result before reading the expected property.
The final binding never runs for abrupt or non-object completions. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.SpeciesPropertyVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence)
open Test262.SpeciesProperties (Constructor Property Store Realm State V Installed)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)

open Test262.SpeciesScripts (initial)
open Test262.SpeciesScripts.SpeciesFlow (save save_effect)

variable {A : Type} {ready : Code A} {invoke : A → ResultCode V}
  {name : String} {h t u : Realm}

def retain (name : String) : Objects.Completion V → Code Unit
  | .normal (.object i) => save true name (.object i)
  | _ => .blocked "expected an object result"

def run (ready : Code A) (invoke : A → ResultCode V) (name : String) : Code Unit :=
  ready.bind fun p => (invoke p).bind (retain name)

theorem retain_iff {out : Objects.Completion V} : Runs machine (retain name out) h () t ↔
    ∃ i, out = .normal (.object i) ∧ SpeciesScripts.bind true h name (.object i) = some t := by
  constructor
  · intro done
    cases out with
    | normal v =>
      cases v with
      | object i =>
        refine ⟨i,rfl,?_⟩
        rw [retain,Flow.Linear.runs_iff,save_effect] at done
        cases b : SpeciesScripts.bind true h name (.object i) with
        | none => rw [b] at done;cases done
        | some z => rw [b] at done;cases done;rfl
      | _ => cases done
    | _ => cases done
  · rintro ⟨i,rfl,bound⟩
    rw [retain,Flow.Linear.runs_iff,save_effect,bound]
    rfl

theorem run_iff : Runs machine (run ready invoke name) initial () t ↔
    ∃ p h i u, effect ready initial = some (p,h) ∧
      Runs machine (invoke p) h (.normal (.object i)) u ∧
      SpeciesScripts.bind true u name (.object i) = some t := by
  rw [run,Flow.Linear.joined]
  constructor
  · rintro ⟨p,h,pre,rest⟩
    obtain ⟨out,u,applied,ok⟩ := Runs.bind_iff.mp rest
    obtain ⟨i,rfl,saved⟩ := retain_iff.mp ok
    exact ⟨_,_,_,_,pre,applied,saved⟩
  · rintro ⟨p,h,i,u,pre,applied,saved⟩
    exact ⟨_,_,pre,Runs.bind_iff.mpr ⟨_,_,applied,retain_iff.mpr ⟨i,rfl,saved⟩⟩⟩

theorem prefix_unique {cmd : Code Unit} (a : Runs machine cmd initial () h)
    (b : Runs machine cmd initial () t) : h = t :=
  congrArg Prod.snd (Option.some.inj ((Flow.Linear.runs_iff.mp a).symm.trans (Flow.Linear.runs_iff.mp b)))

def call (prog : SpeciesProperties.Program) : Code Unit :=
  run (prepare prog) iteration prog.result

theorem call_iff {prog : SpeciesProperties.Program} :
    Runs machine (call prog) initial () t ↔ SpeciesProperties.Returns prog t := by
  rw [call,run_iff,prepare_effect]
  constructor
  · rintro ⟨p,h,i,u,pre,applied,saved⟩
    exact ⟨_,_,_,_,pre,iteration_iff.mp applied,saved⟩
  · rintro ⟨p,h,i,u,pre,applied,saved⟩
    exact ⟨_,_,_,_,pre,iteration_iff.mpr applied,saved⟩

def edit (prog : SpeciesEditProperties.Program) : Code Unit :=
  run (prepareCopy prog) editing prog.result

theorem edit_iff {prog : SpeciesEditProperties.Program} :
    Runs machine (edit prog) initial () t ↔ SpeciesEditProperties.Returns prog t := by
  rw [edit,run_iff,prepare_copy_effect]
  constructor
  · rintro ⟨p,h,i,u,pre,applied,saved⟩
    exact ⟨_,_,_,_,pre,editing_iff.mp applied,saved⟩
  · rintro ⟨p,h,i,u,pre,applied,saved⟩
    exact ⟨_,_,_,_,pre,editing_iff.mpr applied,saved⟩

theorem expectation_free (p : SpeciesProperties.Program) (q : SpeciesEditProperties.Program)
    (expected : Property) :
    call {p with expected := expected} = call p ∧ edit {q with expected := expected} = edit q :=
  ⟨rfl,rfl⟩

end JsProof.JSCert.Registered.SpeciesPropertyVM
