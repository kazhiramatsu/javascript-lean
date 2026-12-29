import Test262AnnexBarrierLayer

/-!
A fresh Script var is non-configurable. Function-local declarations stay local. Induction over the filtered declaration list records the exact cell on both paths, including the extra unselected branch name. Copying the selected function preserves that other name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexBarrier
open Values (Text)
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get)
open ScopeEval (allowed)
open AnnexProperty (permit)

def Cell (home : Home) (x : Name) (s : State) (value : Option V) :=
  match home with
  | .caller => s.locals.read x = value ∧ s.globals.own (key x.spelling) = none
  | .global => s.globals.own (key x.spelling) =
      value.map (fun v => Objects.Descriptor.data v true true false) ∧ s.locals.read x = none

theorem Cell.read (ok : Cell home x s value) : get s home x = value := by
  cases home with
  | caller => exact ok.1
  | global =>
    rw [AnnexEval.get,AnnexEval.own,ok.1]
    cases value <;> rfl

theorem fresh (home : Home) (x : Name) : Cell home x {} none := by
  cases home <;> cases x <;> exact ⟨rfl,rfl⟩

theorem distinct {x y : Name} (diff : x ≠ y) : key x.spelling ≠ key y.spelling := by
  cases x <;> cases y <;> first | exact False.elim (diff rfl) | decide

theorem Cell.created (before : Cell home x s none)
    (ok : AnnexEval.ensure home false x s = some t) : Cell home x t (some .undef) := by
  cases home with
  | caller =>
    rw [AnnexEval.ensure,before.1] at ok
    cases ok
    exact ⟨by cases x <;> rfl,before.2⟩
  | global =>
    obtain ⟨_,created,eq⟩ := unpack ok
    have noneFound : s.globals.own (key x.spelling) = none := before.1
    rw [LexicalDynamic.declare,noneFound] at created
    dsimp only at created
    split at created
    next =>
      cases created
      cases eq
      exact ⟨Objects.Object.own_put ..,before.2⟩
    next => cases created

theorem Cell.other (before : Cell home x s v) (diff : x ≠ y)
    (ok : AnnexEval.ensure home false y s = some t) : Cell home x t v := by
  cases home with
  | caller =>
    rw [AnnexEval.ensure] at ok
    split at ok
    next => cases ok; exact before
    next =>
      cases ok
      cases x <;> cases y <;> first | exact False.elim (diff rfl) | exact before
  | global =>
    obtain ⟨_,created,eq⟩ := unpack ok
    cases eq
    rw [LexicalDynamic.declare] at created
    split at created
    next => cases created; exact before
    next =>
      split at created
      next =>
        cases created
        exact ⟨(Objects.Object.own_put_other _ (distinct diff) _).trans before.1,before.2⟩
      next => cases created

theorem Cell.stable (before : Cell home x s (some v))
    (steps : AnnexEval.Aliases decl home false xs s t) : Cell home x t (some v) := by
  induction steps with
  | nil => exact before
  | skip _ _ ih => exact ih before
  | @accept y _ _ xs _ _ ok _ ih =>
    by_cases same : x = y
    · subst y
      cases (AnnexEval.ensure_existing before.read false).symm.trans ok
      exact ih before
    · exact ih (before.other same ok)

theorem Cell.initialized (before : Cell home x s none)
    (steps : AnnexEval.Aliases .absent home false xs s t) :
    Cell home x t (if x ∈ xs then some .undef else none) := by
  induction steps with
  | nil => exact before
  | @skip y _ _ _ no => cases y <;> cases no
  | @accept y _ _ xs _ _ ok rest ih =>
    by_cases same : x = y
    · subst y
      rw [ite_eq_left (.head _)]
      exact (before.created ok).stable rest
    · have later := ih (before.other same ok)
      by_cases mem : x ∈ xs
      · rw [ite_eq_left (.tail _ mem)]; rw [ite_eq_left mem] at later; exact later
      · have no : x ∉ y::xs := fun h => (List.mem_cons.mp h).elim same mem
        rw [ite_eq_right no]; rw [ite_eq_right mem] at later; exact later

theorem prepared (ok : prepare home path form {} = some s) (x : Name) :
    Cell home x s (if x ∈ names path form then some .undef else none) :=
  (fresh home x).initialized (prepare_iff.mp ok)

theorem Cell.alternate (before : Cell home .alternate s v) (step : Entered home path b s t) :
    Cell home .alternate t v := by
  cases step with
  | keep => exact before
  | publish _ _ installed =>
    have ok := installed.frame
    cases home with
    | caller =>
      obtain ⟨_,_,eq⟩ := unpack ok
      cases eq
      exact before
    | global =>
      obtain ⟨_,written,eq⟩ := unpack ok
      obtain ⟨_,_,_,_,rfl⟩ := AnnexEval.overwrite_iff.mp written
      cases eq
      exact ⟨(Objects.Object.own_put_other _ (distinct (by decide :
        Name.alternate ≠ .f)) _).trans before.1,before.2⟩

theorem Cell.published (before : Cell home .f s (some v)) (step : Entered home path b s t)
    (visible : Eligible path .f) : Cell home .f t (some (enter s b.result).localF) := by
  cases step with
  | keep _ no => exact False.elim (no visible)
  | publish _ _ installed =>
    cases home with
    | caller => exact ⟨installed.target,by rw [installed.isolated rfl]; exact before.2⟩
    | global =>
      obtain ⟨_,_,_,prior,after,locals⟩ := (AnnexEval.global_written installed.frame).2
      change s.globals.own (key "f") = _ at prior
      have src : s.globals.own (key "f") = some (.data v true true false) := before.1
      cases src.symm.trans prior
      exact ⟨after,by rw [locals]; exact before.2⟩

end JsProof.Test262.AnnexBarrier
