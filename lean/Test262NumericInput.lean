import Test262NumericInputRead

/-!
The three profiles are disjoint. The two involving positive finite bases to nonzero powers outside the exact engine-independent branches require an explicit approximation hypothesis. No input in Direct carries that hypothesis.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericInput
open JsProof.Values JsProof.Objects
open JsProof.Test262.NumericGlobals (Predicate Invoked V)
open JsProof.Objects.Conversion (valueOfKey toStringKey)

def check : Program → Bool
  | .loop => true
  | .series p qs => decide (qs ≠ []) && qs.all (fun q => accepts p q reference)

def Effects : Program → Prop
  | .loop => (∃ ns, KeyedValid.NanInputs.inputs = some ns ∧ ns.map Datum.number = roster) ∧
      Traversal ∧ Loop
  | .series p qs => qs ≠ [] ∧
      ∀ q ∈ qs, ∀ choice, (q.arg.conditional = true → Number.isFinite choice = true) →
        Tested p q choice

theorem check_iff : check p = true ↔ Effects p := by
  cases p with
  | loop => exact ⟨fun _ => ⟨roster_eval,traversal,executed⟩,fun _ => rfl⟩
  | series k qs =>
    rw [check,Effects,Bool.and_eq_true,decide_eq_true_eq,checked_all]
    refine and_congr Iff.rfl ⟨?_,?_⟩
    · exact fun ok q mem => universal (ok q mem)
    · exact fun ok q mem => accepts_iff.mpr (ok q mem _ (fun _ => reference_finite))

def approved (profile : Profile) (p : Program) := decide (p.profile = profile) && check p
def Runs (profile : Profile) (p : Program) := p.profile = profile ∧ Effects p

theorem approved_iff : approved profile p = true ↔ Runs profile p := by
  rw [approved,Runs,Bool.and_eq_true,decide_eq_true_eq,check_iff]

theorem conditional_mem (m : q ∈ qs) (yes : q.arg.conditional = true) :
    (qs : List Probe).any (fun row => row.arg.conditional) = true := by
  induction m with
  | head => rw [List.any_cons,yes];rfl
  | tail _ _ ih => rw [List.any_cons,ih,Bool.or_true]

theorem unconditional (ok : Runs .direct (.series p qs)) (q : Probe) (mem : q ∈ qs) :
    q.arg.conditional = false ∧ ∀ x, Tested p q x := by
  have no : ¬ (qs.any (fun row => row.arg.conditional) = true) := by
    intro yes
    have selected := ok.1
    rw [Program.profile,ite_eq_left yes] at selected
    cases selected
  have clear : q.arg.conditional = false := by
    cases eq : q.arg.conditional with
    | false => rfl
    | true => exact (no (conditional_mem mem eq)).elim
  exact ⟨clear,fun x => ok.2.2 q mem x fun yes => by cases clear.symm.trans yes⟩

def Pass (profile : Profile) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs profile p

theorem verified {raw header body : String} {ts p profile}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved profile p = true) (strict : Bool) :
    Pass profile strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass profile strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved profile p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

theorem Pass.certain (ok : Pass .direct strict source) :
    ∃ ts k qs, LexedWith lex strict source ts ∧ parse ts = some (.series k qs) ∧
    qs ≠ [] ∧ ∀ q ∈ qs, q.arg.conditional = false ∧ ∀ x, Tested k q x := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  cases p with
  | loop => cases checked.1
  | series k qs => exact ⟨ts,k,qs,spelling,read,checked.2.1,unconditional checked⟩

end JsProof.Test262.NumericInput
