import Test262TemporalMonthPriorityNumber

/-!
Callback-local variables are reset on every visit. Reject reading a computed month before initialization. The form evaluator fills the property list in the reverse order used by the object literal builder.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthPriority
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom Stored)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan reads)
open FieldOrder (parseCode Code)
open TemporalISOResolution (Context site keys shape supported Trial initial witness)
open TemporalFieldOrder (Prepared prepares prepared)
open IntrinsicOwn (Reads)
open Assign (lengthKey indexKey)
variable {S : Type} {w t u v z : World S} {r : Realm} {e : TypeErrorInfo}
  {f : Family} {a i j fn n : Nat} {strict : Bool} {xs : Bag} {s : Text} {fault : Fault}

inductive Entry where
  | constant (part : Part) (atom : Atom)
  | code
  | number
  | bounded
  | symbol
  deriving Lean.ToExpr

structure Form where
  fields : List Entry
  expected : Fault
  deriving Lean.ToExpr

structure Local where
  code : Option Text := none
  number : Option Nat := none
  bounded : Option Nat := none

def Entry.eval (env : Local) : Entry → Option (Part × Atom)
  | .constant k a => some (k,a)
  | .code => do return (.monthCode,.text (← env.code))
  | .number => do return (.month,.int (← env.number))
  | .bounded => do return (.month,.int (← env.bounded))
  | .symbol => some (.year,.int 0)

def Entry.symbolic : Entry → Bool
  | .symbol => true
  | _ => false

def Form.eval (q : Form) (env : Local) : Option InputBag := do
  let xs ← q.fields.mapM (Entry.eval env)
  return ⟨xs,q.fields.any Entry.symbolic,q.expected⟩

inductive Action where
  | deriveMonth
  | clampMonth
  | test (input : Form)
  deriving Lean.ToExpr

def allowed (f : Family) (env : Local) (q : Form) :=
  (q.eval env).any (eligible f)

def validate (f : Family) (env : Local) : List Action → Bool
  | [] => true
  | .test q :: rest => allowed f env q && validate f env rest
  | .deriveMonth :: rest =>
    match env.code,env.number with
    | some x,none =>
      match derived x with
      | some n => validate f {env with number := some n} rest
      | none => false
    | _,_ => false
  | .clampMonth :: rest =>
    match env.number,env.bounded with
    | some n,none =>
      match clamped n with
      | some m => validate f {env with bounded := some m} rest
      | none => false
    | _,_ => false

inductive Body (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (f : Family) :
    Local → World S → List Action → World S → Prop where
  | done {env w : _} : Body strict r e fn f env w [] w
  | test {env w u t q x rest : _} : Form.eval q env = some x → Run strict r e fn f x w u →
      Body strict r e fn f env u rest t → Body strict r e fn f env w (.test q :: rest) t
  | number {env : Local} {code n w rest t : _} : env.code = some code → env.number = none →
      Derived code n → Body strict r e fn f {env with number := some n} w rest t →
      Body strict r e fn f env w (.deriveMonth :: rest) t
  | bounded {env : Local} {n m w rest t : _} : env.number = some n → env.bounded = none →
      Clamped n m → Body strict r e fn f {env with bounded := some m} w rest t →
      Body strict r e fn f env w (.clampMonth :: rest) t

theorem applied (strict : Bool) (c : Context r e fn f w) {q : Form} {env : Local}
    (ok : allowed f env q = true) :
    ∃ x u, q.eval env = some x ∧ Run strict r e fn f x w u ∧ w.extendsHeap u := by
  unfold allowed at ok
  cases h : q.eval env with
  | none => rw [h] at ok; cases ok
  | some x =>
    rw [h] at ok
    obtain ⟨u,call,more⟩ := run strict c (x := x) ok
    exact ⟨x,u,rfl,call,more⟩

theorem body (strict : Bool) (c : Context r e fn f w) {as : List Action} {env : Local}
    (ok : validate f env as = true) :
    ∃ t, Body strict r e fn f env w as t ∧ w.extendsHeap t := by
  induction as generalizing w env with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons a rest ih =>
    cases a with
    | test q =>
      rw [validate,Bool.and_eq_true] at ok
      obtain ⟨x,u,eval,call,wu⟩ := applied strict c ok.1
      obtain ⟨t,more,ut⟩ := ih (c.more wu) ok.2
      exact ⟨_,.test eval call more,World.append wu ut⟩
    | deriveMonth =>
      rw [validate] at ok
      split at ok
      · next x hx hn =>
        split at ok
        · next n eq =>
          obtain ⟨t,more,wt⟩ := ih c ok
          exact ⟨_,.number hx hn (derived_ok eq) more,wt⟩
        · cases ok
      · cases ok
    | clampMonth =>
      rw [validate] at ok
      split at ok
      · next n hn hb =>
        split at ok
        · next m eq =>
          obtain ⟨t,more,wt⟩ := ih c ok
          exact ⟨_,.bounded hn hb (clamped_ok eq) more,wt⟩
        · cases ok
      · cases ok

end JsProof.Test262.TemporalMonthPriority
