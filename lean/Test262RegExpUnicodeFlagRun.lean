import Test262RegExpUnicodeFlagStep

/-! Begin with one uninitialized var in the descriptor realm. Run
all writes and observations in the order supplied by the Script. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeFlag
open Objects
open RegExpClosures (Frame declare declared localVar)

structure Program where
  name : String
  body : List Statement
  deriving Lean.ToExpr

def execute (name : String) : Frame → List Statement → Option Frame
  | x,[] => some x
  | x,cmd :: rest => do
    let y ← step name x cmd
    execute name y rest

inductive Executed (name : String) : Frame → List Statement → Frame → Prop where
  | nil : Executed name x [] x
  | cons : Step name x cmd y → Executed name y rest z → Executed name x (cmd :: rest) z

theorem executed (ok : execute name x body = some z) : Executed name x body z := by
  induction body generalizing x with
  | nil => cases ok;exact .nil
  | cons cmd rest ih =>
    rw [execute] at ok
    obtain ⟨y,first,tail⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih tail)

def begin (name : String) := declare RegExpAttributes.initial name (.value (.datum .undef))

def check (p : Program) := ((begin p.name).bind fun x => execute p.name x p.body).isSome

def Verified (p : Program) :=
  ∃ x z, begin p.name = some x ∧ localVar x.heap p.name = some .undef ∧
    Executed p.name x p.body z

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases found : begin p.name with
  | none => rw [found] at ok;cases ok
  | some x =>
    rw [found] at ok
    obtain ⟨v,t,_,made,_,read⟩ := declared found
    cases made with
    | value val =>
      cases val
      cases hit : execute p.name x p.body with
      | none => change (execute _ _ _).isSome = true at ok;rw [hit] at ok;cases ok
      | some z => exact ⟨x,z,found,read,executed hit⟩

end JsProof.Test262.RegExpUnicodeFlag
