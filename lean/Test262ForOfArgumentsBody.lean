import Test262ForOfArgumentsProduct

/-!
A body transition records the captured value, expected value and
both intermediate effects. A failed comparison invalidates the whole
proposed history. No post-failure state is claimed for rejected inputs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Arguments
/-- The call arguments and formal parameter list are linked by construction. -/
inductive Call where
  | inspect (actuals : List Atom)
  | mutate (actuals expected : List Atom)
  | aliasing (a b c : Atom) (expected : List Atom)
  deriving Lean.ToExpr

structure Program where
  strict : Bool
  invocation : Call
  count : Nat
  deriving Lean.ToExpr

def Call.actuals : Call → List Atom
  | .inspect xs | .mutate xs _ => xs
  | .aliasing a b c _ => [a,b,c]

def Call.formals (strict : Bool) : Call → Option Triple
  | .aliasing a b c _ => some (triple strict a b c)
  | _ => none

def Program.begin (p : Program) :=
  initial p.invocation.actuals (p.invocation.formals p.strict)

def before (call : Call) (f : Frame) (i : Nat) : Option Frame :=
  match call,f.params with
  | .aliasing ..,some p => some (rotate f.args p i)
  | .inspect _,none | .mutate ..,none => some f
  | _,_ => none

def expected (f : Frame) (i : Nat) : Call → Option Atom
  | .inspect _ => lookup f.args i
  | .mutate _ xs | .aliasing _ _ _ xs => Objects.Arguments.atIndex xs i

def after (c : Call) (f : Frame) (next : Nat) : Option Frame :=
  match c with
  | .mutate .. =>
    if next < Objects.Arrays.maxLength then
      (doubleAt f.args next).map fun r => { f with args := r }
    else none
  | _ => some f

structure Visit where
  value : Atom
  rhs : Atom

def Visit.ok (v : Visit) : Bool := decide (v.value = v.rhs)

/-- The first lookup precedes writes to a,b,c. The read of the
right-hand side follows those writes. Mutation by index uses ++i. -/
def visit (call : Call) (i : Nat) (f : Frame) : Option (Visit × Frame) := do
  let x ← lookup f.args i
  let g ← before call f i
  let y ← expected g i call
  let t ← after call g (i+1)
  pure (⟨x,y⟩,t)

inductive Visited (c : Call) (i : Nat) (f : Frame) : Visit → Frame → Prop
  | checked : lookup f.args i = some x → before c f i = some g →
      expected g i c = some y → after c g (i+1) = some t →
      Visited c i f ⟨x,y⟩ t

theorem visited_iff {c i f v t} : visit c i f = some (v,t) ↔ Visited c i f v t := by
  constructor
  · intro ok
    rw [visit] at ok
    obtain ⟨x,hx,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨g,hg,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨y,hy,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨t,ht,ok⟩ := GeneratorMeta.unpack ok
    cases ok
    exact .checked hx hg hy ht
  · intro h
    cases h with
    | checked hx hg hy ht =>
      exact Objects.Assign.bind_some_iff.mpr ⟨_,hx,
        Objects.Assign.bind_some_iff.mpr ⟨_,hg,Objects.Assign.bind_some_iff.mpr ⟨_,hy,
          Objects.Assign.bind_some_iff.mpr ⟨_,ht,rfl⟩⟩⟩⟩

theorem before_length {c i f g n} (ok : before c f i = some g)
    (len : f.Length n) : g.Length n := by
  unfold before at ok
  cases c <;> cases h : f.params with
  | none =>
    rw [h] at ok
    cases ok <;> exact len
  | some p =>
    rw [h] at ok
    cases ok <;> exact (rotate_length ..).trans len

theorem after_length {c j f g n} (ok : after c f j = some g)
    (len : f.Length n) : g.Length n := by
  cases c with
  | inspect | aliasing => cases ok; exact len
  | mutate =>
    rw [after] at ok
    split at ok
    · rename_i small
      cases h : doubleAt f.args j with
      | none => rw [h] at ok; cases ok
      | some o =>
        rw [h] at ok
        cases ok
        exact (doubled small h).1.trans len
    · cases ok

theorem Visited.length {c i f v t n} (h : Visited c i f v t)
    (len : f.Length n) : t.Length n := by
  cases h with
  | checked _ hg _ ht => exact after_length ht (before_length hg len)

end JsProof.Test262.ForOf.Arguments
