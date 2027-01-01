import FlowModuleSpaceObserve

/-!
Every continuation step checks that the imported namespace is still in
scope. Only the last assertion can witness a fully executed failure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleSpaceComposition
open ModuleImportSpace (Engine Reaction Report Request Goal Evidence observer)
open ModuleNamespace (Action Term Assertion World)
open ModuleLocals (query after_query query_eq record)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def body (r : Request) : List Action → Code World Bool
  | [] => .read fun s => insist (r.present s) (.done true)
  | a::rest => .read fun s =>
    insist (r.present s) <|
      (step r a).bind fun ok =>
        if ok then body r rest else insist rest.isEmpty (.done false)

theorem body_eq (r code s) :
    effect (body r code) s = (ModuleImportSpace.execute r s code).map Prod.swap := by
  induction code generalizing s with
  | nil =>
    rw [body,effect,ModuleImportSpace.execute]
    cases r.present s <;> rfl
  | cons a rest ih =>
    rw [body,effect,ModuleImportSpace.execute]
    cases r.present s with
    | false => rfl
    | true =>
      change effect (Flow.Plan.bind (step r a) _) s =
        Option.map Prod.swap (Option.bind (ModuleImportSpace.next r s a) _)
      rw [Flow.Linear.sequence,step_eq]
      rcases ModuleImportSpace.next r s a with _|⟨t,_|_⟩
      · rfl
      · cases rest <;> rfl
      · exact ih t

variable {r : Request} {s t : World} {xs ys : List Action} {b : Bool}

theorem body_iff : Runs machine (body r xs) s b t ↔
    ModuleImportSpace.execute r s xs = some (t,b) := by
  rw [Flow.Linear.runs_iff,body_eq]
  rcases ModuleImportSpace.execute r s xs with _|⟨m,d⟩ <;>
    constructor <;> intro h <;> cases h <;> rfl

theorem checked_iff : Runs machine (body r xs) s true t ↔ ModuleImportSpace.Checked r s xs t :=
  body_iff.trans ⟨ModuleImportSpace.checked,ModuleImportSpace.Checked.result⟩

theorem append : Runs machine (body r (xs ++ ys)) s true t ↔
    ∃ mid, Runs machine (body r xs) s true mid ∧ Runs machine (body r ys) mid true t := by
  rw [checked_iff]
  induction xs generalizing s with
  | nil =>
    constructor
    · intro right
      have ready : r.present s = true := by cases right <;> assumption
      exact ⟨s,checked_iff.mpr (.done ready),checked_iff.mpr right⟩
    · rintro ⟨_,left,right⟩
      cases checked_iff.mp left
      exact checked_iff.mp right
  | cons a xs ih =>
    constructor
    · intro run
      cases run with
      | step present first more =>
        obtain ⟨mid,left,right⟩ := ih.mp more
        exact ⟨mid,checked_iff.mpr (.step present first (checked_iff.mp left)),right⟩
    · rintro ⟨mid,left,right⟩
      cases checked_iff.mp left with
      | step present first more =>
        exact .step present first (ih.mpr ⟨mid,checked_iff.mpr more,right⟩)

theorem last_check (run : Runs machine (body r xs) s false t) :
    ∃ before a m, xs = before ++ [.observe a] ∧ Runs machine (body r before) s true m ∧
      Runs machine (judge r a) m false m ∧ t = {m with checks := m.checks+1} := by
  induction xs generalizing s with
  | nil =>
    have bad := body_iff.mp run
    rw [ModuleImportSpace.execute] at bad
    obtain ⟨_,_,bad⟩ := Objects.Assign.bind_some_iff.mp bad
    cases bad
  | cons a rest ih =>
    rw [body,Flow.Runs.read_iff] at run
    cases h : r.present s with
    | false => rw [h] at run; cases run
    | true =>
      rw [h] at run
      obtain ⟨ok,m,one,tail⟩ := Flow.Runs.bind_iff.mp run
      cases ok with
      | false =>
        cases rest with
        | cons => cases tail
        | nil =>
          cases tail
          cases a with
          | observe check =>
            exact ⟨[],check,s,rfl,checked_iff.mpr (.done h),observed one⟩
          | _ =>
            obtain ⟨_,_,_,bad⟩ := Flow.Runs.bind_iff.mp one
            cases bad
      | true =>
        obtain ⟨prior,c,z,rfl,pass,test⟩ := ih tail
        have eq : ModuleImportSpace.next r s a = some (m,true) := by
          rw [Flow.Linear.runs_iff,step_eq] at one
          rcases lookup : ModuleImportSpace.next r s a with _|⟨_,_⟩ <;>
            rw [lookup] at one <;> cases one <;> rfl
        exact ⟨a::prior,c,z,rfl,checked_iff.mpr (.step h eq (checked_iff.mp pass)),test⟩

end JsProof.Test262.ModuleSpaceComposition
