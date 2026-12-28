import Test262RegExpEscapeCall

/-! Const bindings are initialized in order. A reference must already
be initialized, even when an equally spelled global exists. The
expected string is read separately after the escape call. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpEscape
open Values (Text)
open Objects
open RegExpMatch (Resolved)

abbrev Env := List (String × Text)

inductive Term where
  | literal (s : Text)
  | codes (s : List Nat)
  | ref (name : String)
  deriving Lean.ToExpr, Repr

def lookup (name : String) : Env → Option Text
  | [] => none
  | (n,s) :: xs => if n = name then some s else lookup name xs

def value (env : Env) : Term → Option Text
  | .literal s | .codes s => if Strings.allowed s then some s else none
  | .ref n => lookup n env

inductive Given (env : Env) : Term → Text → Prop where
  | literal : Text.Representable s → Given env (.literal s) s
  | codes : Resolved initial fromRefs → Text.Representable s → Units s s → Given env (.codes s) s
  | ref : lookup n env = some s → Given env (.ref n) s

theorem given (ok : value e t = some s) : Given e t s := by
  cases t with
  | ref => exact .ref ok
  | literal u =>
    rw [value] at ok
    split at ok
    next yes => cases ok;exact .literal (Strings.allowed_iff.mp yes)
    next => cases ok
  | codes u =>
    rw [value] at ok
    split at ok
    next yes =>
      cases ok
      have valid := Strings.allowed_iff.mp yes
      exact .codes installed.fromCodes valid (units valid.1)
    next => cases ok

inductive Stmt where
  | bind (n : String) (x : Term)
  | same (input expected : Term)
  deriving Lean.ToExpr, Repr

abbrev Program := List Stmt

def step (env : Env) : Stmt → Option Env
  | .bind n x => do
    guard (lookup n env).isNone
    return (n,← value env x) :: env
  | .same a b => do
    let input ← value env a
    let result ← output input
    let expected ← value env b
    if result = expected then some env else none

inductive Stepped (e : Env) : Stmt → Env → Prop where
  | bind : lookup n e = none → Given e x s → Stepped e (.bind n x) ((n,s) :: e)
  | same : Given e a input → Escaped input result → Given e b result → Stepped e (.same a b) e

theorem stepped (ok : step e x = some t) : Stepped e x t := by
  cases x with
  | bind n x =>
    cases fresh : lookup n e with
    | some => rw [step,fresh] at ok;cases ok
    | none =>
      rw [step,fresh] at ok
      cases read : value e x with
      | none => rw [read] at ok;cases ok
      | some v => rw [read] at ok;cases ok;exact .bind fresh (given read)
  | same a b =>
    obtain ⟨input,read,tail⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨result,call,rest⟩ := Objects.Assign.bind_some_iff.mp tail
    obtain ⟨expected,seen,done⟩ := Objects.Assign.bind_some_iff.mp rest
    split at done
    next eq => cases done;cases eq;exact .same (given read) (escaped call) (given seen)
    next => cases done

def run : Env → Program → Option Env
  | e,[] => some e
  | e,x :: xs => (step e x).bind fun t => run t xs

inductive Ran : Env → Program → Env → Prop where
  | nil : Ran e [] e
  | cons : Stepped e x t → Ran t xs u → Ran e (x :: xs) u

theorem ran (ok : run e xs = some u) : Ran e xs u := by
  induction xs generalizing e with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    obtain ⟨t,first,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih rest)

def check (p : Program) := (run [] p).isSome
def Verified (p : Program) := Installed ∧ ∃ t, Ran [] p t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases result : run [] p with
  | none => rw [result] at ok;cases ok
  | some t => exact ⟨installed,t,ran result⟩

end JsProof.Test262.RegExpEscape
