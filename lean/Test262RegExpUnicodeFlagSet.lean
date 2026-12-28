import Test262RegExpUnicodeFlagDefine

/-! Right-hand sides are ordinary primitive literals, well-known
symbols resolved in the current state or fresh empty object literals.
Only successful assignments enter the next Script statement. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeFlag
open Objects
open RegExpClosures (Frame Base top)
open RegExpFlags (Flag)
open RegExpMatchReject (put written)
open StringScripts (World getter proto)

inductive Input where
  | atom (a : RegExpProtocol.Operand)
  | object
  deriving Lean.ToExpr

def eval (h : World) : Input → Option (Objects.Value × World)
  | .atom a => do return (← a.eval h none,h)
  | .object =>
    let (j,u) := h.allocate (proto 0)
    some (.object j,u)

inductive Evaluated (h : World) : Input → Objects.Value → World → Prop where
  | atom : RegExpProtocol.Evaluated h none a v → Evaluated h (.atom a) v h
  | object : h.allocate (proto 0) = (j,u) → h.node j = none → Evaluated h .object (.object j) u

theorem evaluated (ok : eval h x = some (v,t)) : Evaluated h x v t := by
  cases x with
  | atom =>
    rw [eval] at ok
    obtain ⟨a,read,rest⟩ := Assign.bind_some_iff.mp ok
    cases rest;exact .atom (RegExpProtocol.evaluated read)
  | object => cases ok;exact .object rfl (h.allocate_fresh (proto 0))

def assign (x : Frame) (name : String) (f : Flag) (a : Input) : Option Frame := do
  let i ← Base.id top x.heap (.named name)
  let (v,h) ← eval x.heap a
  return {x with heap := ← put h i f.key v}

def Assigned (x : Frame) (name : String) (f : Flag) (a : Input) (y : Frame) :=
  ∃ i v h, Base.id top x.heap (.named name) = some i ∧ Evaluated x.heap a v h ∧
    Objects.Set getter h i f.key v (.object i) 3 (.normal true,y.heap) ∧ y = {x with heap := y.heap}

theorem assigned (ok : assign x name f a = some y) : Assigned x name f a y := by
  obtain ⟨i,ref,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,h⟩,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨t,wrote,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨i,v,h,ref,evaluated read,written wrote,rfl⟩

end JsProof.Test262.RegExpUnicodeFlag
