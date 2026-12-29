import Test262AnnexEval
import Test262AnnexPropertyHeap

/-!
ECMA-262 edition 16 B.3.2.1–2, B.3.3 and B.3.4. The static name test precedes block selection. Check enclosing lexical declarations, loop and switch heads, catch patterns and parameter exclusion. A simple catch identifier has the web-legacy exception. Selection allocates a lexical function even when an outer copy is forbidden.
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

/-- The enclosing scopes that contribute to the replacement test.
A formal parameter separately excludes the copy in B.3.2.1. -/
inductive Layer where
  | block (x : Name)
  | cases (x : Name)
  | iteration (x : Name)
  | destructuredCatch (x : Name)
  | namedCatch (x : Name)
  | parameter (x : Name)
  deriving Lean.ToExpr

def Layer.conflict : Layer → Option Name
  | .block x | .cases x | .iteration x | .destructuredCatch x | .parameter x => some x
  | .namedCatch _ => none

def eligible (path : List Layer) (x : Name) :=
  path.all fun l => decide (l.conflict ≠ some x)

def Eligible (path : List Layer) (x : Name) :=
  ∀ l ∈ path, l.conflict ≠ some x

theorem eligible_iff : eligible path x = true ↔ Eligible path x := by
  induction path with
  | nil => exact ⟨(fun _ _ h => nomatch h),fun _ => rfl⟩
  | cons l ls ih =>
    rw [eligible,List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨here,rest⟩ q mem
      cases mem with
      | head => exact here
      | tail _ later => exact ih.mp rest q later
    · intro ok
      exact ⟨ok _ (.head _),ih.mpr (fun _ later => ok _ (.tail _ later))⟩

theorem named_catch (path : List Layer) (caught x : Name) :
    Eligible (.namedCatch caught :: path) x ↔ Eligible path x := by
  constructor
  · exact fun ok _ hit => ok _ (.tail _ hit)
  · intro ok l hit
    cases hit with
    | head => intro eq;cases eq
    | tail _ later => exact ok _ later

theorem destructured (path : List Layer) (x : Name) :
    ¬ Eligible (.destructuredCatch x :: path) x := fun ok => ok _ (.head _) rfl

theorem formal (path : List Layer) (x : Name) :
    ¬ Eligible (.parameter x :: path) x := fun ok => ok _ (.head _) rfl

def names (path : List Layer) (form : Form) :=
  form.declarations.filter (eligible path)

theorem names_iff : x ∈ names path form ↔ x ∈ form.declarations ∧ Eligible path x := by
  rw [names,List.mem_filter,eligible_iff]

theorem main_iff : Name.f ∈ names path form ↔ Eligible path .f :=
  ⟨fun ok => (names_iff.mp ok).2,fun ok => names_iff.mpr ⟨AnnexEval.contains _,ok⟩⟩

def prepare (home : Home) (path : List Layer) (form : Form) (s : State) :=
  AnnexEval.bindings .absent home false (names path form) s

theorem prepare_iff : prepare home path form s = some t ↔
    AnnexEval.Aliases .absent home false (names path form) s t :=
  AnnexEval.bindings_iff

def enterBlock (home : Home) (path : List Layer) (b : Block) (s : State) : Option State :=
  if eligible path .f then AnnexEval.executeBlock home b s
  else some (enter s b.result).state

inductive Entered (home : Home) (path : List Layer) (b : Block) (s : State) : State → Prop
  | publish : b.form.selected = some .f → Eligible path .f →
      AnnexEval.Installed home b.result s t → Entered home path b s t
  | keep : b.form.selected = some .f → ¬ Eligible path .f →
      Entered home path b s (enter s b.result).state

theorem enter_iff : enterBlock home path b s = some t ↔ Entered home path b s t := by
  constructor
  · intro ok
    rw [enterBlock] at ok
    split at ok
    next yes =>
      obtain ⟨chosen,published⟩ := AnnexEval.executeBlock_iff.mp ok
      exact .publish chosen (eligible_iff.mp yes) published
    next no =>
      cases ok
      exact .keep (AnnexEval.selects _) (fun h => no (eligible_iff.mpr h))
  · intro ok
    rw [enterBlock]
    cases ok with
    | publish selected yes copy =>
      rw [ite_eq_left (eligible_iff.mpr yes)]
      exact AnnexEval.executeBlock_iff.mpr ⟨selected,copy⟩
    | keep _ no => exact ite_eq_right (fun h => no (eligible_iff.mp h))

theorem Entered.call (step : Entered home path b s t) :
    AnnexEval.invoke t (enter s b.result).localF = some b.result.value := by
  cases step with
  | publish _ _ copy => exact copy.call
  | keep => exact AnnexEval.newly_callable ..

theorem Entered.framed (step : Entered home path b s t) (blocked : ¬ Eligible path .f) :
    t.globals = s.globals ∧ t.locals = s.locals ∧ t.checked = s.checked := by
  cases step with
  | publish _ yes => exact False.elim (blocked yes)
  | keep => exact ⟨rfl,rfl,rfl⟩

theorem Entered.published (step : Entered home path b s t) (yes : Eligible path .f) :
    get t home .f = some (enter s b.result).localF := by
  cases step with
  | publish _ _ copy => exact copy.target
  | keep _ no => exact False.elim (no yes)

theorem Entered.checked (step : Entered home path b s t) : t.checked = s.checked := by
  cases step with
  | publish _ _ copy => exact copy.unchanged
  | keep => rfl

end JsProof.Test262.AnnexBarrier
