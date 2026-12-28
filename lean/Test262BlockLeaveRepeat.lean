import Test262BlockBindings
import Test262ClassicForLabelRead

/-!
A finite counted for loop. Reaching zero remaining iterations also requires the actual false test. In a nested body the mandatory first inner turn leaves by continue label. Its header resets j to zero, the initializer is pure and its test is checked on that unchanged value. Only the outer counter advances.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockLeave
open Values (Text Number)
open GeneratorMeta (V key ascii num str unpack repack)
open BlockBindings (Binder Literal Atom Expr Event Op Cmd Exit Exec run run_iff restore literal noneCmd sequence)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
abbrev Frame := BlockBindings.State

structure Iteration where
  stem : Text
  append : Bool
  deriving Lean.ToExpr

def Iteration.value (p : Iteration) (i : String) : BlockBindings.Expr :=
  if p.append then .add (.literal (.text p.stem)) (.name i)
  else literal (.text p.stem)

structure Counted where
  limit : Nat
  outer : Iteration
  inner : Option (Nat × Iteration)
  deriving Lean.ToExpr

def localX (v : BlockBindings.Expr) (body : Cmd) : Cmd :=
  .scope [⟨"x",false⟩] (.seq (.step (.init "x" v)) body)

def Counted.label (p : Counted) := if p.inner.isSome then "label" else ""

def Counted.body (p : Counted) :=
  let jump : Cmd := .step (.jump true p.label)
  let rest := match p.inner with
    | none => jump
    | some (_,inner) => Cmd.seq (.step (.write "j" (literal (.number 0))))
        (localX (inner.value "j") jump)
  localX (p.outer.value "i") rest

def test (s : Frame) (i : String) (limit : Nat) : Option Bool := do
  let .primitive (.number n) ← s.load i | none
  pure (n.lt (Number.ofNat limit))

def hits (p : Counted) (c : Exit) (t : Frame) :=
  match c with
  | .jump true target =>
    decide (p.label = target) &&
    match p.inner with
    | none => true
    | some (m,_) =>
      decide (t.load "j" = some (num 0)) && decide (test t "j" m = some true)
  | _ => false

def increment : Cmd :=
  .step (.write "i" (.add (.name "i") (.literal (.number 1))))

def repeatLoop (p : Counted) : Nat → Frame → Option Frame
  | 0,s => do
    guard (test s "i" p.limit = some false)
    pure s
  | fuel+1,s => do
    guard (test s "i" p.limit = some true)
    let (c,t) ← run p.body s
    guard (hits p c t)
    let (.normal,u) ← run increment t | none
    repeatLoop p fuel u

inductive Turns (p : Counted) : Nat → Frame → Frame → Prop
  | stop (last : test s "i" p.limit = some false) : Turns p 0 s s
  | more (testTrue : test s "i" p.limit = some true)
      (body : Exec p.body s c t) (transfer : hits p c t = true)
      (tick : Exec increment t .normal u) (rest : Turns p n u v) :
      Turns p (n+1) s v

theorem repeat_iff {p n s v} : repeatLoop p n s = some v ↔ Turns p n s v := by
  induction n generalizing s with
  | zero =>
    rw [repeatLoop]
    constructor
    · intro h
      obtain ⟨_,test,h⟩ := unpack h
      cases h
      exact .stop (allowed test)
    · intro h
      cases h with | stop test => exact repack (permit test) rfl
  | succ n ih =>
    rw [repeatLoop]
    constructor
    · intro h
      obtain ⟨_,test,h⟩ := unpack h
      obtain ⟨⟨c,t⟩,body,h⟩ := unpack h
      obtain ⟨_,jump,h⟩ := unpack h
      obtain ⟨⟨next,u⟩,tick,h⟩ := unpack h
      cases next <;> try cases h; done
      exact .more (allowed test) (run_iff.mp body) (allowed jump) (run_iff.mp tick) (ih.mp h)
    · intro h
      cases h with
      | more test body jump tick rest =>
        exact repack (permit test) (repack body.run_eq (repack (permit jump)
          (repack tick.run_eq (ih.mpr rest))))

theorem joined {p c t} (ok : hits p c t = true) :
    c = .jump true p.label := by
  cases c with
  | jump continueFlag target =>
    cases continueFlag with
    | false => cases ok
    | true =>
      have eq := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).1
      rw [eq]
  | _ => cases ok

theorem inner_escapes {p c t m body} (ok : hits p c t = true)
    (nested : p.inner = some (m,body)) :
    c = .jump true "label" ∧ t.load "j" = some (num 0) ∧ test t "j" m = some true := by
  cases joined ok
  rw [hits,nested] at ok
  rw [Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨by rw [Counted.label,nested];rfl,of_decide_eq_true ok.2.1,of_decide_eq_true ok.2.2⟩

end JsProof.Test262.BlockLeave
