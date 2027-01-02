import JModelReadProgram
import Test262MathExact

/-!
The caller evaluates every actual argument before selecting the ones the
intrinsic uses. Conversions follow selection. Even an ignored argument can
block execution. Evaluation of this expression language preserves bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.MathExpression
open Test262 MathExact Values Flow.Linear
abbrev Scope := MathExact.Env

def Keeps {A : Type} (x : Code Scope A) (s : Scope) (v : Option A) : Prop :=
  effect x s = v.map (fun a => (a,s))

variable {A B : Type} {s t : Scope} {value : A}
  {v : Option A} {x : Code Scope A} {k : A → Code Scope B}

theorem Keeps.next {f : A → Option B} (read : Keeps x s v)
    (thenRun : ∀ a, Keeps (k a) s (f a)) :
    Keeps (x.bind k) s (v >>= f) := by
  rw [Keeps,sequence,read]
  cases v with
  | none => rfl
  | some a => exact thenRun a

theorem Keeps.load {f : A → Option B} (thenRun : ∀ a, Keeps (k a) s (f a)) :
    Keeps (fetch v k) s (v >>= f) := by
  cases v with
  | none => rfl
  | some a => exact thenRun a

theorem Keeps.trace (read : Keeps x s v) :
    ReadProgram.Trace x s value t ↔ v = some value ∧ t = s := by
  rw [ReadProgram.Trace,Flow.Linear.trace_iff,read]
  cases v with
  | none => exact ⟨fun h => (by cases h),fun h => (by cases h.1)⟩
  | some a =>
    constructor
    · intro ok; cases ok; exact ⟨rfl,rfl⟩
    · rintro ⟨h,rfl⟩; cases h; rfl

def numbers : List Datum → Code Scope (List Number)
  | [] => .done []
  | d::ds => fetch (toNumber d) fun n =>
    (numbers ds).bind fun tail => .done (n::tail)

theorem converted (s : Scope) (args : List Datum) :
    Keeps (numbers args) s (convert args) := by
  induction args with
  | nil => rfl
  | cons d ds ih =>
    rw [numbers,convert]
    exact Keeps.load (fun _ => ih.next (fun _ => rfl))

mutual
  def expression : Term → Code Scope Datum
    | .atom a => .read fun env => fetch (a.value env) Flow.Plan.done
    | .signed neg arg => (expression arg).bind fun v =>
      fetch (toNumber v) fun n => .done (.number (if neg then n.negate else n))
    | .binary op a b => (expression a).bind fun x =>
      (expression b).bind fun y => fetch (arithmetic op x y) fun n => .done (.number n)
    | .call m args => (arguments args).bind fun vs =>
      (numbers (m.used vs)).bind fun ns => fetch (compute ns m) fun y => .done (.number y)
  def arguments : Arguments → Code Scope (List Datum)
    | .nil => .done []
    | .more t ts => (expression t).bind fun v =>
      (arguments ts).bind fun vs => .done (v :: vs)
end

mutual
  theorem expression_eq (s : Scope) (arg : Term) :
      Keeps (expression arg) s (eval s arg) := by
    cases arg with
    | atom a =>
      rw [expression,eval,Keeps,effect,Flow.Linear.lookup]
      cases a.value s <;> rfl
    | signed neg t =>
      rw [expression,eval]
      exact (expression_eq s t).next (fun _ => Keeps.load (fun _ => rfl))
    | binary op a b =>
      rw [expression,eval]
      exact (expression_eq s a).next fun _ =>
        (expression_eq s b).next fun _ => Keeps.load fun _ => rfl
    | call m args =>
      rw [expression,eval]
      exact (arguments_eq s args).next fun vs =>
        (converted s (m.used vs)).next fun _ => Keeps.load fun _ => rfl
  theorem arguments_eq (s : Scope) (args : Arguments) :
      Keeps (arguments args) s (values s args) := by
    cases args with
    | nil => rfl
    | more t ts =>
      rw [arguments,values]
      exact (expression_eq s t).next fun _ =>
        (arguments_eq s ts).next fun _ => rfl
end

theorem observed {a v} (run : ReadProgram.Trace (expression a) s v t) :
    Evaluated s a v ∧ t = s := by
  obtain ⟨ok,unchanged⟩ := (expression_eq s a).trace.mp run
  exact ⟨evaluated s a ok,unchanged⟩

end JsProof.JSCert.Registered.MathExpression
