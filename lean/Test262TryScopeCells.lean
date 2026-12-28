import Test262ParameterScopeClosure
import Test262Assert
import Test262ThrowValueLaws

/-!
The three regions denote the surrounding Script, the catch parameter and the catch block. Closure creation captures the active chain. Variable assignment resolves a cell first. Initialization of a lexical declaration fills an already-created uninitialized cell.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryScope
open ParameterScope (Store Chain Region Closure Cell globals parameters variables Resolves)
open JsProof.Values (Datum)
open GeneratorMeta (unpack repack)

inductive Effect where
  | initX (v : Datum)
  | assign (v : Datum)
  | capture (target : String)
  deriving Lean.ToExpr

def save (name : String) (env : Chain) (s : Store) :=
  ParameterScope.Capture.save ⟨name,"x"⟩ s env

def Effect.update (env : Chain) (s : Store) : Effect → Option Store
  | .initX v => do
    let frame :: _ := env | none
    let some none := s.slot frame "x" | none
    pure (s.put frame "x" (some (.value v)))
  | .assign v => s.assign "x" env (.value v)
  | .capture name => save name env s

inductive Changed (env : Chain) (s : Store) : Effect → Store → Prop
  | initX : env = frame :: rest → s.slot frame "x" = some none →
    Changed env s (.initX v) (s.put frame "x" (some (.value v)))
  | assign : Resolves s "x" env frame → s.slot frame "x" = some (some old) →
    Changed env s (.assign v) (s.put frame "x" (some (.value v)))
  | capture : Resolves s target env frame → s.slot frame target = some (some old) →
    Changed env s (.capture target) (s.put frame target (some (.function ⟨env,"x"⟩)))

theorem do_assign {env s frame old name} (resolved : Resolves s name env frame)
    (hit : s.slot frame name = some (some old)) (v : Cell) :
    s.assign name env v = some (s.put frame name (some v)) := by
  rw [Store.assign,ParameterScope.resolve_iff.mpr resolved]
  exact repack rfl (repack hit rfl)

theorem update_iff {env s t a} :
    Effect.update env s a = some t ↔ Changed env s a t := by
  constructor
  · cases a with
    | initX v =>
      intro ok
      cases env with
      | nil => cases ok
      | cons frame rest =>
        rw [Effect.update] at ok
        cases hit : s.slot frame "x" with
        | none => rw [hit] at ok;cases ok
        | some value =>
          rw [hit] at ok
          cases value with
          | none => cases ok;exact .initX rfl hit
          | some => cases ok
    | assign v =>
      intro ok
      obtain ⟨_,_,resolved,hit,rfl⟩ := ParameterScope.assigned ok
      exact .assign resolved hit
    | capture target =>
      intro ok
      obtain ⟨_,_,resolved,hit,rfl⟩ :=
        ParameterScope.assigned (show Store.assign s target env (.function ⟨env,"x"⟩) =
          some t from ok)
      exact .capture resolved hit
  · intro ok
    cases ok with
    | initX eq hit =>
      cases eq
      rw [Effect.update]
      rw [hit];rfl
    | assign resolved hit | capture resolved hit => exact do_assign resolved hit _

inductive Effects (env : Chain) : List Effect → Store → Store → Prop
  | nil : Effects env [] s s
  | cons : Changed env s a u → Effects env as u t → Effects env (a :: as) s t

def applyAll (env : Chain) : List Effect → Store → Option Store
  | [],s => some s
  | a::as,s => do
    let u ← Effect.update env s a
    applyAll env as u

theorem apply_iff {env as s t} : applyAll env as s = some t ↔ Effects env as s t := by
  constructor
  · induction as generalizing s with
    | nil => intro ok;cases ok;exact .nil
    | cons a as ih =>
      rw [applyAll]
      intro ok
      obtain ⟨_,first,more⟩ := unpack ok
      exact .cons (update_iff.mp first) (ih more)
  · intro ok
    induction ok with
    | nil => rfl
    | cons one _ ih =>
      rw [applyAll]
      exact repack (update_iff.mpr one) ih

theorem saved {name env s t} (ok : Changed env s (.capture name) t) :
    ∃ whereAt, Resolves s name env whereAt ∧
      t.slot whereAt name = some (some (.function ⟨env,"x"⟩)) := by
  cases ok with
  | capture path _ => exact ⟨_,path,Store.put_here ..⟩

end JsProof.Test262.TryScope
