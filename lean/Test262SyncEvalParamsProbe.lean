import Test262SyncEvalParamsAssertion

/-!
The first client tests absence using in before entering and after catching the expected exception. The other client compares the saved global value using SameValue. A successful body read requires a local arguments binding from direct eval.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.SyncEvalParams
open AsyncEvalParams (Constructor property same)

def Target.before (t : Target) (g : Global) : Bool :=
  match t with
  | .ordinary _ => g.isNone
  | .arrow _ => true

def Target.after (t : Target) (g h : Global) : Bool :=
  match t with
  | .ordinary _ => h.isNone
  | .arrow _ => same (property h) (property g)

theorem initial (t : Target) : t.before none = true := by cases t <;> rfl

theorem final_probe (t : Target) (g : Global) (ok : t.before g = true) :
    t.after g g = true := by
  cases t with
  | ordinary _ => exact ok
  | arrow _ => exact AsyncEvalParams.unchanged _

def Target.observe (t : Target) (error : Constructor) (g : Global) : Bool :=
  t.before g && (t.invoke g).any (fun out => decide (out.entry = .syntaxError) &&
    decide (error = .syntax) && t.after g out.state.global)

def Target.Expected (t : Target) (error : Constructor) : Prop :=
  error = .syntax ∧ ∃ d, AsyncEvalParams.Inner.parse t.text = some d ∧
    ScopeEval.Clash d.name.spelling t.interval

theorem Target.observe_iff (t : Target) (error : Constructor) (g : Global) :
    t.observe error g = true ↔ t.before g = true ∧ t.Expected error := by
  rw [observe,Bool.and_eq_true]
  unfold Expected invoke
  cases read : AsyncEvalParams.Inner.parse t.text with
  | none =>
    constructor
    · rintro ⟨_,bad⟩; cases bad
    · rintro ⟨_,_,_,bad,_⟩; cases bad
  | some d =>
    change _ ∧ (t.call d g).any _ = true ↔ _
    constructor
    · rintro ⟨pre,ok⟩
      cases call : t.call d g with
      | none => rw [call] at ok; cases ok
      | some out =>
        rw [call,Option.any_some,Bool.and_eq_true,Bool.and_eq_true,
          decide_eq_true_eq,decide_eq_true_eq] at ok
        obtain ⟨entry,state⟩ := out
        obtain ⟨⟨h,want⟩,_⟩ := ok
        change entry = .syntaxError at h
        cases h
        exact ⟨pre,want,d,rfl,((t.error_iff ..).mp call).1⟩
    · rintro ⟨pre,rfl,other,eq,fail⟩
      cases eq
      rw [t.skipped d g fail,Option.any_some]
      exact ⟨pre,final_probe t g pre⟩

def Arrow.finish (a : Arrow) (b : Block) (g : Global) : Option (Receipt × Global) := do
  guard (a.position = .absent)
  let d ← AsyncEvalParams.Inner.parse a.text
  guard (d.name = .arguments)
  let call ← (Target.arrow a).call d g
  guard (call.entry = .ordinaryBody)
  let r ← b.run call.state
  return (r,(call.state.enter b.binding).global)

def Arrow.observe (a : Arrow) (b : Block) (g : Global) : Bool :=
  (a.finish b g).any (fun (r,final) =>
    decide (r.stop = .complete) && (Target.arrow a).after g final)

def Arrow.Expected (a : Arrow) (b : Block) : Prop :=
  a.position = .absent ∧
  ∃ rhs, AsyncEvalParams.Inner.parse a.text = some ⟨.arguments,rhs⟩ ∧
    b.Expected (b.binding.shadows (Cell.initialize rhs))
      (if a.captures then some (Cell.initialize rhs) else none)

end JsProof.Test262.SyncEvalParams
