import FlowClassForbiddenCall
import Test262FunctionForbiddenFacts

/-!
An arrow and an ordinary function run immediately. A generator instead
returns a suspended activation. Only next and next().value enter its body.
The helper read and numeric increment use the method machine verbatim.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FunctionForbiddenComposition
open Classes.Restricted (Probe Own Suffix)
open Classes.RestrictedFlow (World Seen machine projection)
open FunctionRestricted (Shape Binding Entry)
open Flow (Runs)

open Classes.RestrictedFlow (require requires query query_exact compare compare_iff
  after increment increment_iff final)
open FunctionRestricted (checked)

abbrev Code := Classes.RestrictedFlow.Task

def test (f : Binding) : Probe → Code Unit
  | .direct k expected => .read fun _ => require (f.own k = expected)
  | .indirect b => (query b).bind (compare b.expected)

def body (f : Binding) (q : Probe) : Code Unit :=
  (test f q).bind fun _ => increment

inductive Activation where
  | returned
  | suspended (f : Binding) (probe : Probe)

def call (f : Binding) (q : Probe) : Code Activation :=
  match f.shape with
  | .generator => .done (.suspended f q)
  | .arrow | .ordinary => (body f q).bind fun _ => .done .returned

def resume (how : Suffix) : Activation → Code Seen
  | .returned => if how = .call then .done .ignored else .blocked "generator expected"
  | .suspended f q =>
      if how = .call then .blocked "suspended body"
      else (body f q).bind fun _ => .done (projection how)

def invoke (f : Binding) (q : Probe) (how : Suffix) : Code Seen :=
  (call f q).bind (resume how)

variable {f : Binding} {q : Probe} {how : Suffix} {s t : World} {seen : Seen}

theorem test_iff :
    Runs machine (test f q) s () t ↔ checked f s.host q ∧ after s q = t := by
  cases q with
  | direct => exact Runs.read_iff.trans requires
  | indirect b =>
    rw [test,Runs.bind_iff,after,checked]
    constructor
    · rintro ⟨_,_,read,done⟩
      obtain ⟨rfl,rfl⟩ := query_exact.mp read
      exact compare_iff.mp done
    · exact fun ok => ⟨_,_,query_exact.mpr ⟨rfl,rfl⟩,compare_iff.mpr ok⟩

theorem body_iff :
    Runs machine (body f q) s () t ↔
      checked f s.host q ∧ s.count < 9007199254740991 ∧ final s q = t := by
  have unchanged : (after s q).count = s.count := by cases q <;> rfl
  rw [body,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,first,last⟩
    obtain ⟨checked,rfl⟩ := test_iff.mp first
    rw [increment_iff,unchanged] at last
    exact ⟨checked,last⟩
  · rintro ⟨checked,small,rfl⟩
    exact ⟨(),_,test_iff.mpr ⟨checked,rfl⟩,
      increment_iff.mpr ⟨unchanged.symm ▸ small,by rw [unchanged]; rfl⟩⟩

theorem suspended (kind : f.shape = .generator) :
    Runs machine (call f q) s (.suspended f q) s := by
  rw [call,kind]; exact .done

theorem invoke_iff : Runs machine (invoke f q how) s seen t ↔
    Entry f.shape how ∧ Runs machine (body f q) s () t ∧ projection how = seen := by
  rw [invoke,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,start,last⟩
    rw [call] at start
    cases shape : f.shape with
    | ordinary | arrow =>
      rw [shape] at start
      obtain ⟨run,rfl⟩ := Classes.RestrictedFlow.after_check.mp start
      cases how <;> cases last
      exact ⟨by constructor,run,rfl⟩
    | generator =>
      rw [shape] at start
      cases start
      cases how with
      | call => cases last
      | next | nextValue =>
        exact ⟨by constructor,Classes.RestrictedFlow.after_check.mp last⟩
  · rintro ⟨entry,run,rfl⟩
    generalize shape : f.shape = kind at entry
    cases entry with
    | ordinary | arrow =>
      rw [call,shape]
      exact ⟨_,_,Classes.RestrictedFlow.after_check.mpr ⟨run,rfl⟩,.done⟩
    | resumed | projected =>
      exact ⟨_,_,suspended shape,Classes.RestrictedFlow.after_check.mpr ⟨run,rfl⟩⟩

end JsProof.Test262.FunctionForbiddenComposition
