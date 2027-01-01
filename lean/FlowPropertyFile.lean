import FlowPropertySamples

/-!
A property sample and its complement share one observation history.
Projection is bidirectional at every initial state, and the exact
resulting history is determined by the script's source.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.PropertyEscapes.Composition
open Values (Text)
open RegExp.Property Flow Flow.Linear
variable {id : Nat} {neg : Bool} {input : Text}

variable {p : PropertyEscapes.Program} {s t : State}
  {mode : Bool} {src : String}

def scriptPlan (p : PropertyEscapes.Program) : Code State Unit :=
  (sample p.code false p.positive).bind fun _ => exclude p.code p.negative

def observed (p : PropertyEscapes.Program) (s : State) : State :=
  finalState p.code p.negative (finish p.code false p.positive s)

structure File (p : PropertyEscapes.Program) (s t : State) : Prop where
  known : p.code < UCD.count
  aliases : (entry p.code).names ≠ []
  positive : Input p.code false p.positive
  negative : permitted p.code p.negative
  run : VM.Trace expansion (VM.start (scriptPlan p) s) (VM.start (.done ()) t)

theorem file_iff :
    File p s t ↔ p.code < UCD.count ∧ (entry p.code).names ≠ [] ∧
      Checked p.code false p.positive ∧ Last p.code p.negative ∧ t = observed p s := by
  constructor
  · intro ok
    have run := VM.execution_iff.mp ok.run
    rw [scriptPlan,Runs.bind_iff] at run
    obtain ⟨⟨⟩,_,head,tail⟩ := run
    obtain ⟨positive,rfl⟩ := (sample_iff ok.aliases).mp ⟨ok.positive,head⟩
    exact ⟨ok.known,ok.aliases,positive,(exclude_iff ok.aliases).mp ⟨ok.negative,tail⟩⟩
  · rintro ⟨known,aliases,positive,negative,rfl⟩
    obtain ⟨cond,head⟩ := (sample_iff (s := s) aliases).mpr ⟨positive,rfl⟩
    obtain ⟨allowed,tail⟩ := (exclude_iff (s := finish p.code false p.positive s)
      aliases).mpr ⟨negative,rfl⟩
    exact ⟨known,aliases,cond,allowed,VM.execution_iff.mpr (head.bind tail)⟩

theorem File.determined (f : File p s t) : t = observed p s :=
  (file_iff.mp f).2.2.2.2

theorem all_states :
    Executes mode src p ↔
      (∃ header, headerOK header = true ∧ src = script mode (header ++ p.source)) ∧
      ∀ w, File p w (observed p w) := by
  constructor
  · intro x
    exact ⟨x.source,fun _ => file_iff.mpr ⟨x.known,x.aliases,x.matched,x.excluded,rfl⟩⟩
  · rintro ⟨bound,all⟩
    obtain ⟨known,aliases,matched,excluded,_⟩ := file_iff.mp (all ([],[]))
    exact ⟨bound,known,aliases,matched,excluded⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ p : PropertyEscapes.Program, ∃ header, headerOK header = true ∧
    effective = script strict (header ++ p.source) ∧ ∀ w, File p w (observed p w)

theorem pass_iff : Pass mode src ↔ PropertyEscapes.Pass mode src := by
  refine exists_congr fun p => ?_
  rw [all_states]
  exact ⟨fun ⟨h,ok,src,run⟩ => ⟨⟨h,ok,src⟩,run⟩,fun ⟨⟨h,ok,src⟩,run⟩ => ⟨h,ok,src,run⟩⟩

end JsProof.Test262.PropertyEscapes.Composition
