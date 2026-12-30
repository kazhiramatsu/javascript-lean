import Test262StringPointBulkApply

/-! Direct calls evaluate the arguments from left to right. A plain
object receives the real Object.prototype conversions. Range errors
are distinguished from TypeErrors and unsupported numeric input. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 3100000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringPointBulk
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open Objects.Compound.Power (Engine Inputs ExactAt)
open Assign (indexKey lengthKey)
open JsProof.Test262.Compound.ArithmeticNumber (sum)
open StringCodes (Expected)

inductive Formula where
  | literal (n : Nat)
  | add (a b : Nat)
  deriving Repr, Lean.ToExpr

def Formula.eval : Formula → Option Number
  | .literal n => some (.ofNat n)
  | .add a b => sum (.ofNat a) (.ofNat b)

def Formula.value : Formula → Nat
  | .literal n => n
  | .add a b => a+b

def Formula.ok (x : Formula) : Bool :=
  let cp := x.value
  decide (cp < 0x110000 ∧ x.eval = some (.ofNat cp) ∧
    StringCodes.fragment .points (.ofNat cp) = some (Text.encode cp) ∧
    (Text.encode cp).length ≤ 2)

def Bulk (engine : Engine) (cap : Nat) (x : Formula) :=
  Inputs 2 15 ∧ initialValue engine = some (.ofNat count) ∧
  Names 34 "Math" (.object mathId) ∧ Names mathId "pow" (.object powId) ∧
  Names 1 "push" (.object pushId) ∧ StringCodes.Selected initial .points initial ∧
  Names fn "apply" (.object applyId) ∧ x.value < 0x110000 ∧
  x.eval = some (.ofNat x.value) ∧ Applied count x.value (Text.encode x.value) cap

theorem bulk {x : Formula} (ok : x.ok = true)
    (exact : ExactAt engine 2 15) (room : count ≤ cap) : Bulk engine cap x := by
  have ⟨limit,eq,frag,small⟩ := of_decide_eq_true ok
  have ⟨sel,math,pow,app,push,_⟩ := installed
  exact ⟨(started exact).1,(started exact).2,math,pow,push,sel,app,limit,eq,
    applied room (StringCodes.fragment_iff.mp frag) small⟩

inductive Argument where
  | literal (d : Datum)
  | formula (x : Formula)
  | empty
  deriving Repr, Lean.ToExpr

def argument (h : World) : Argument → Option (Objects.Value × World)
  | .literal d => some (.primitive d,h)
  | .formula x => do return (.primitive (.number (← x.eval)),h)
  | .empty => some (StringScripts.fresh h (StringScripts.proto 0))

def args (h : World) : List Argument → Option (List Objects.Value × World)
  | [] => some ([],h)
  | arg :: xs => do
    let (v,t) ← argument h arg
    let (vs,u) ← args t xs
    return (v::vs,u)

inductive Arguments : World → List Argument → List Objects.Value → World → Prop where
  | done : Arguments h [] [] h
  | literal : Arguments h xs vs t → Arguments h (.literal d :: xs) (.primitive d :: vs) t
  | formula {x : Formula} : x.eval = some n → Arguments h xs vs t →
      Arguments h (.formula x :: xs) (.primitive (.number n) :: vs) t
  | empty {h : World} : h.allocate (StringScripts.proto 0) = (i,s) → h.node i = none →
      Arguments s xs vs t → Arguments h (.empty :: xs) (.object i :: vs) t

theorem arguments (ok : args h xs = some (vs,t)) : Arguments h xs vs t := by
  induction xs generalizing h vs with
  | nil => cases ok; exact .done
  | cons x xs ih =>
    obtain ⟨⟨v,s⟩,first,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,second,done⟩ := Assign.bind_some_iff.mp more
    cases done
    have run := ih second
    cases x with
    | literal => cases first; exact .literal run
    | formula =>
      obtain ⟨_,numeric,yes⟩ := Assign.bind_some_iff.mp first
      cases yes
      exact .formula numeric run
    | empty =>
      cases first
      exact .empty rfl (h.allocate_fresh (StringScripts.proto 0)) run

def direct (xs : List Argument) (want : Expected) : Bool :=
  (do
    let (vs,t) ← args initial xs
    let (r,u) ← StringCodes.walk StringCalls.ops .points t [] vs
    return StringCodes.observe u r want : Option Bool).getD false

def Direct (xs : List Argument) (want : Expected) :=
  StringCodes.Selected initial .points initial ∧
  ∃ vs t r u, Arguments initial xs vs t ∧ StringCodes.Walk StringCalls.ops .points t [] vs (r,u) ∧
    StringCodes.Observed u r want

theorem directed (ok : direct xs want = true) : Direct xs want := by
  unfold direct at ok
  cases a : args initial xs with
  | none => rw [a] at ok;cases ok
  | some pair =>
    obtain ⟨vs,t⟩ := pair
    rw [a] at ok
    dsimp only [Bind.bind,Option.bind] at ok
    cases b : StringCodes.walk StringCalls.ops .points t [] vs with
    | none => rw [b] at ok;cases ok
    | some pair =>
      obtain ⟨r,u⟩ := pair
      rw [b] at ok
      exact ⟨installed.1,vs,t,r,u,arguments a,StringCodes.walk_iff.mp b,
        StringCodes.observed ok⟩

end JsProof.Test262.StringPointBulk
