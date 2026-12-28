import Test262AsyncGeneratorBrandReaction

/-!
Acceptance requires one successful report and a permutation of the declared
reaction sites. Reordering callbacks is still constrained by the queue.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorBrand
open Async (Outcome unitResult)

theorem extract_exists {x : Site} {xs : List Site} (mem : x ∈ xs) :
    ∃ ys, extract x xs = some ys := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rw [extract]
    by_cases eq : x = y
    · rw [ite_eq_left eq]
      exact ⟨_,rfl⟩
    · rw [ite_eq_right eq]
      cases mem with
      | head => exact False.elim (eq rfl)
      | tail _ h =>
        obtain ⟨_,found⟩ := ih h
        rw [found]
        exact ⟨_,rfl⟩

theorem covered_iff {seen sites} : covered seen sites = true ↔ List.Perm seen sites := by
  refine ⟨covered_order,?_⟩
  intro h
  induction seen generalizing sites with
  | nil =>
    cases sites with
    | nil => rfl
    | cons => cases h.length_eq
  | cons x xs ih =>
    obtain ⟨ys,found⟩ := extract_exists (h.mem_iff.mp (List.Mem.head _))
    rw [covered,found]
    exact ih (h.trans (extracted found).symm).cons_inv

def Expected (n : Nat) : Job → Prop
  | (.inspect i ctor,r) => r = .rejected (.object i) ∧ (ctor = .type ∨ ctor = .error)
  | (.collect _,r) | (.done,r) => r = .fulfilled Async.undef
  | (.pass,r) => r = .fulfilled (.object n)

theorem verified_iff {n j} : verified n j = true ↔ Expected n j := by
  obtain ⟨k,r⟩ := j
  cases k with
  | inspect => rw [verified,Bool.and_eq_true,expected,decide_eq_true_iff]; rfl
  | _ => rw [verified,decide_eq_true_iff]; rfl

theorem checked_iff {n js} : checked n js = true ↔ ∀ j ∈ js, Expected n j := by
  refine ⟨fun h j mem => verified_iff.mp (checked_ok h j mem),?_⟩
  intro h
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [checked,Bool.and_eq_true]
    exact ⟨verified_iff.mpr (h _ (.head _)),ih (fun x mem => h x (.tail _ mem))⟩

def rules (p : Program) : PromiseSpec.Client Site Log where
  start := Initial p
  react := Reaction p
  accept s := s.actor.reports = [Async.undef] ∧
    (∀ j ∈ s.jobs, Expected p.calls.length j) ∧ List.Perm (s.jobs.map tag) p.sites

theorem implements (p : Program) : PromiseSpec.Implements p.driver (rules p) := by
  refine ⟨?_,fun _ _ _ _ _ => reaction_iff,?_⟩
  · intro l ops
    change some (p.initial,p.commands) = some (l,ops) ↔ Initial p l ops
    rw [Option.some.injEq,initial_iff]
  · intro s
    change p.accept s = true ↔ _
    rw [Program.accept,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_iff,
      checked_iff,covered_iff,and_assoc]
    rfl

def Interpreted (strict : Bool) (source : String) :=
  ∃ ts p jobs, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
    PromiseSpec.Conforms (rules p) jobs

theorem interpreted_iff {strict source} : Interpreted strict source ↔ Pass strict source := by
  constructor
  · rintro ⟨ts,p,jobs,lex,parsed,accepted⟩
    exact ⟨ts,p,lex,parsed,(PromiseSpec.passes_iff (implements p)).mpr ⟨jobs,accepted⟩⟩
  · rintro ⟨ts,p,lex,parsed,h⟩
    obtain ⟨jobs,ok⟩ := (PromiseSpec.passes_iff (implements p)).mp h
    exact ⟨ts,p,jobs,lex,parsed,ok⟩

end JsProof.Test262.AsyncGeneratorBrand
