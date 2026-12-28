import Test262DateGetterRead

/-!
The current millisecond is quantified in the proof, never sampled by
Lean. Calls that use the clock here observe only the result type of
getTimezoneOffset. The other expressions are independent of the clock.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateGetter
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open GeneratorMeta (unpack)
open DateExpr (Evaluated evaluated)

def Argument.eval (env : DateExpr.Env) (now : Int) : Argument → Option Dates.Input
  | .invalid => some .invalid
  | .fields p => some (.fields p)
  | .millis e => (e.eval env).map Dates.Input.millis
  | .now => some (.millis now)

inductive Arguments (env : DateExpr.Env) (now : Int) : Argument → Dates.Input → Prop where
  | invalid : Arguments env now .invalid .invalid
  | fields : Arguments env now (.fields p) (.fields p)
  | millis : Evaluated env e n → Arguments env now (.millis e) (.millis n)
  | nowTime : Arguments env now .now (.millis now)

theorem arguments {arg env now x} (ok : Argument.eval env now arg = some x) :
    Arguments env now arg x := by
  cases arg with
  | now => cases ok; exact .nowTime
  | invalid => cases ok; exact .invalid
  | fields => cases ok; exact .fields
  | millis e =>
    cases h : e.eval env with
    | none => rw [Argument.eval,h] at ok; cases ok
    | some n => rw [Argument.eval,h] at ok; cases ok; exact .millis (evaluated h)

def Expect.matches (out : Epoch) : Expect → Bool
  | .numeric x => decide (out = x)
  | .negativeZero => false
  | .typeName s => decide (s = ascii "number")

inductive Matches (out : Epoch) : Expect → Prop where
  | numeric : Matches out (.numeric out)
  | typeName : Matches out (.typeName (ascii "number"))

theorem matched {out what} (ok : Expect.matches out what = true) : Matches out what := by
  cases what with
  | numeric e => rw [Expect.matches,decide_eq_true_eq] at ok; rw [ok]; exact .numeric
  | typeName s => rw [Expect.matches,decide_eq_true_eq] at ok; rw [ok]; exact .typeName
  | negativeZero => cases ok

def projection (env : DateExpr.Env) (now : Int) (r : Row) : Option Epoch := do
  let x ← r.arg.eval env now
  let e ← x.eval
  readUTC r.method e

def test (env : DateExpr.Env) (m : Method) (r : Row) : Bool :=
  decide (m = r.method) && match r.arg with
  | .now => decide (r.method = .offset) &&
      match r.expected with
      | .typeName s => decide (s = ascii "number")
      | _ => false
  | _ => match projection env 0 r with
    | some out => r.expected.matches out
    | none => false

def Success (env : DateExpr.Env) (now : Int) (r : Row) :=
  ∃ x e out, Arguments env now r.arg x ∧ Construct x e ∧ e.Valid ∧
    readUTC r.method e = some out ∧ Matches out r.expected

theorem projected {env now r out} (ok : projection env now r = some out)
    (goal : Expect.matches out r.expected = true) : Success env now r := by
  obtain ⟨x,args,ok⟩ := unpack ok
  obtain ⟨e,built,read⟩ := unpack ok
  exact ⟨x,e,out,arguments args,(construct built).1,(construct built).2,read,matched goal⟩

theorem current {now : Int} (valid : (Epoch.finite now).Valid) :
    Construct (.millis now) (.finite now) := by
  have inRange : -limit ≤ now ∧ now ≤ limit := valid
  have good : exact now = true := decide_eq_true
    ⟨Int.le_trans (by decide : -9007199254740991 ≤ -limit) inRange.1,
      Int.le_trans inRange.2 (by decide : limit ≤ 9007199254740991)⟩
  have h := Construct.millis good
  rw [Epoch.clip,ite_eq_left inRange] at h
  exact h

theorem tested {env m r} (ok : test env m r = true) (now : Int)
    (valid : (Epoch.finite now).Valid) : m = r.method ∧ Success env now r := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨eq,ok⟩ := ok
  refine ⟨eq,?_⟩
  cases a : r.arg with
  | now =>
    rw [a] at ok
    obtain ⟨off,k⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨_,_,.finite 0,by rw [a]; exact .nowTime,current valid,valid,?_,?_⟩
    · rw [of_decide_eq_true off]; rfl
    · cases tag : r.expected <;> rw [tag] at k
      · cases k
      · cases k
      · rw [of_decide_eq_true k]; exact .typeName
  | invalid | millis _ | fields _ =>
    rw [a] at ok
    have constant : projection env now r = projection env 0 r := by
      unfold projection
      rw [a]
      rfl
    cases hit : projection env 0 r <;> rw [hit] at ok
    · cases ok
    · exact projected (constant.trans hit) ok

end JsProof.Test262.DateGetter
