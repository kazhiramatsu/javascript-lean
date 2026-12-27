import Test262KeyedEffectsRead

/-!
A shared, live table and a trace of the exact observer labels. Edits
are ordinary calls on the source receiver. The projected callback state
keeps the Set table, log and iterator counters separate.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
structure Effects where
  live : Keyed.Table
  rev : List Text := []
  opened : Bool := false
  index : Nat := 0
  returns : Nat := 0
  closed : Bool := false
  deriving Repr, Lean.ToExpr

def Effects.events (h : Effects) := h.rev.reverse
def Effects.log (h : Effects) (x : Text) := {h with rev := x::h.rev}
def Effects.next (h : Effects) := {h with index := h.index+1}
def Effects.finish (h : Effects) := {h with closed := true}

def applyEdit (s : Effects) : Edit → Effects
  | .log x => s.log x
  | .insert d => {s with live := Keyed.Combine.insertKey (.primitive d) s.live}
  | .erase d => {s with live := Keyed.erase (Keyed.canonical (.primitive d)) s.live}

def applyAll (s : Effects) : List Edit → Effects
  | [] => s
  | e::es => applyAll (applyEdit s e) es

def Performed (s t : Effects) : Edit → Prop
  | .log x => t = s.log x
  | .insert d =>
    t = {s with live := t.live} ∧ ∀ reg i, Keyed.Executes reg .set i s.live
      (.store (.primitive d) (.primitive d)) ⟨.normal (.object i),t.live⟩
  | .erase d =>
    t = {s with live := t.live} ∧ ∀ reg i, ∃ b, Keyed.Executes reg .set i s.live
      (.remove (.primitive d)) ⟨.normal (flag b),t.live⟩

inductive PerformedAll : Effects → List Edit → Effects → Prop
  | nil : PerformedAll s [] s
  | cons : Performed s t e → PerformedAll t rest z → PerformedAll s (e::rest) z

variable {s t z : Effects} {e : Edit} {es : List Edit} {reg : Keyed.Registered}

theorem pushed (s : Effects) (x : Text) : (s.log x).events = s.events ++ [x] :=
  List.reverse_cons

theorem apply_iff : applyEdit s e = t ↔ Performed s t e := by
  cases e with
  | log x => exact eq_comm
  | insert d =>
    constructor
    · rintro rfl;exact ⟨rfl,fun _ _ => Keyed.run_iff.mp rfl⟩
    · rintro ⟨eq,ok⟩
      have ran := Keyed.run_iff.mpr (ok (fun _ => false) 0)
      cases t;cases ran;cases eq;rfl
  | erase d =>
    constructor
    · rintro rfl;exact ⟨rfl,fun _ _ => ⟨_,Keyed.run_iff.mp rfl⟩⟩
    · rintro ⟨eq,ok⟩
      obtain ⟨_,done⟩ := ok (fun _ => false) 0
      have ran := Keyed.run_iff.mpr done
      cases t;cases ran;cases eq;rfl

theorem edits_iff : applyAll s es = z ↔ PerformedAll s es z := by
  constructor
  · intro eq
    induction es generalizing s with
    | nil => cases eq;exact .nil
    | cons e es ih => exact .cons (apply_iff.mp rfl) (ih eq)
  · intro proof
    induction proof with
    | nil => rfl
    | cons one _ rest => rw [applyAll,apply_iff.mpr one];exact rest

theorem PerformedAll.valid (proof : PerformedAll s es z) (ok : Keyed.Valid reg .set s.live) :
    Keyed.Valid reg .set z.live := by
  induction proof with
  | nil => exact ok
  | @cons s t e rest z one _ ih =>
    apply ih
    cases e with
    | log _ => cases one;exact ok
    | insert _ => exact (one.2 reg 0).preserves ok
    | erase _ =>
      obtain ⟨_,done⟩ := one.2 reg 0
      exact done.preserves ok

def result (v : V) : Reply → Option Bool
  | .yes b => some b
  | .abrupt => none
  | .includes xs => some (xs.any fun d => ArraySearch.equal .includes (.primitive d) v)
  | .indexOf xs => some (xs.any fun d => ArraySearch.equal .indexOf (.primitive d) v)

def finishHas (s : Effects) (v : V) (r : Reply) : Option (Bool × Effects) := do
  return (← result v r,s)

def branch (v : V) (fallback : Reply) (s : Effects) : List Arm → Option (Bool × Effects)
  | [] => finishHas s v fallback
  | a::more =>
    if ObjectBox.strict v (.primitive a.matchValue) then
      let t := applyAll s a.effects
      match a.stop with
      | none => branch v fallback t more
      | some reply => finishHas t v reply
    else branch v fallback s more

def has (f : Has) (s : Effects) (v : V) :=
  branch v f.fallback (applyAll s f.before) f.arms

theorem always_throws (s : Effects) (v : V) : has {} s v = none := rfl

theorem nan_search :
    result (.primitive (.number .nan)) (.includes [.number .nan]) = some true ∧
    result (.primitive (.number .nan)) (.indexOf [.number .nan]) = some false := ⟨rfl,rfl⟩
end JsProof.Test262.KeyedEffects
