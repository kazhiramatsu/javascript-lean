import Test262ClassicForInEvalRead

/-!
The same direct-eval sequence must succeed in both language modes. The program check extracts the actual array allocation and sequence of hits. Evaluation observes declarations through the mode-specific counter state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForInEval
open JsProof.Objects (Heap)
open ForOf (Scalar)

def result (strict : Bool) : Scalar → List Query → Scalar
  | v,[] => v
  | v,q::qs => result strict (after strict v q).caller qs

theorem Sequence.outcome {h strict v qs u} (ok : Sequence h strict v qs u) :
    result strict v qs = u := by
  induction ok with
  | nil => rfl
  | cons head _ ih =>
    obtain ⟨_,_,_,r⟩ := head.inner
    rw [result,← r]
    exact ih

def run (strict : Bool) (p : Program) : Option Scalar := do
  let h ← create p.elements
  visit h strict (.num p.value) p.queries

def check (p : Program) : Bool :=
  (run false p).isSome && (run true p).isSome

def Observed (strict : Bool) (p : Program) : Prop :=
  ∃ h, create p.elements = some h ∧
    Sequence h strict (.num p.value) p.queries (result strict (.num p.value) p.queries)

theorem one_iff {strict p} : (run strict p).isSome = true ↔ Observed strict p := by
  constructor
  · intro ok
    cases ran : run strict p with
    | none => rw [ran] at ok;cases ok
    | some u =>
      obtain ⟨h,init,hit⟩ := GeneratorMeta.unpack ran
      have seq := visit_iff.mp hit
      exact ⟨h,init,seq.outcome.symm ▸ seq⟩
  · rintro ⟨h,init,steps⟩
    unfold run
    rw [init]
    change (visit _ _ _ _).isSome = true
    rw [visit_iff.mpr steps]
    rfl

theorem check_iff {p} : check p = true ↔ ∀ strict, Observed strict p := by
  rw [check,Bool.and_eq_true,one_iff,one_iff]
  refine ⟨?_,fun h => ⟨h false,h true⟩⟩
  intro h strict
  cases strict with
  | false => exact h.1
  | true => exact h.2

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Source ts p ∧
    Observed strict p ∧ ∀ mode, Observed mode p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,complete parsed,
    check_iff.mp ok strict,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,toks,parsed,_,_,both⟩ := ok
  exact ⟨ts,p,toks,parsed,check_iff.mpr both⟩

def writes : List Query → Bool
  | [] => false
  | .declare _ :: _ => true
  | _ :: qs => writes qs

theorem sloppy_result (v : Scalar) (qs : List Query) :
    result false v qs = if writes qs then .bool true else v := by
  induction qs generalizing v with
  | nil => rfl
  | cons q qs ih =>
    rw [result,ih]
    cases q with
    | declare => cases w : writes qs <;> rfl
    | binding | literal => rfl

theorem visible_assignment {p} (ok : Observed false p) (has : writes p.queries = true) :
    ∃ h, create p.elements = some h ∧ Sequence h false (.num p.value) p.queries (.bool true) := by
  obtain ⟨h,init,seq⟩ := ok
  rw [sloppy_result,has] at seq
  exact ⟨h,init,seq⟩

theorem strict_preserves {p} (ok : Observed true p) :
    result true (.num p.value) p.queries = .num p.value := by
  obtain ⟨_,_,seq⟩ := ok
  exact seq.strict.symm

end JsProof.Test262.ClassicForInEval
