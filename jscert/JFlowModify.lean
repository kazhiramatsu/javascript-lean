import JFlowWrites

/-!
Equivalences between statement programs. They quantify over both exits,
the entire final world and every guarded interpretation of a call.
A compound assignment reads the current binding before it runs the RHS.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Modify
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Integers Frames Bindings Writes
variable {m : Module} {s t : World} {sys : Machine} {keys : List String} {f : InputsByName}
  {rights : Rights} {key : String} {e : Flow.Expr} {ss : List Stmt} {op : Binary}
  {out : Flow.Exit Unit} {r : Reply}

theorem through {A B : Type} {p q : Action A} {k : A → Action B} {b : Flow.Exit B}
    (same : ∀ {a u}, Runs sys p s a u ↔ Runs sys q s a u) :
    Runs sys (Act.bind p k) s b t ↔ Runs sys (Act.bind q k) s b t := by
  unfold Act.bind
  rw [Runs.bind_iff,Runs.bind_iff]
  apply exists_congr
  intro a
  apply exists_congr
  intro u
  exact and_congr_left fun _ => same

theorem assoc {A B C : Type} {p : Action A} {k : A → Action B} {g : B → Action C}
    {b : Flow.Exit C} :
    Runs sys (Act.bind (Act.bind p k) g) s b t ↔
      Runs sys (Act.bind p fun x => Act.bind (k x) g) s b t := by
  unfold Act.bind
  rw [Runs.bind_iff,Runs.bind_iff]
  constructor
  · rintro ⟨y,v,run,last⟩
    obtain ⟨x,u,step,next⟩ := Runs.bind_iff.mp run
    refine ⟨x,u,step,?_⟩
    cases x with
    | error => cases next; exact last
    | ok => exact next.bind last
  · rintro ⟨x,u,step,rest⟩
    cases x with
    | error => exact ⟨_,_,step.bind .done,rest⟩
    | ok =>
      obtain ⟨_,_,mid,last⟩ := Runs.bind_iff.mp rest
      exact ⟨_,_,step.bind mid,last⟩

def reuse {a b : Stmt} (proof : Blocks.Program m keys (a :: ss) rights)
    (same : ∀ {cs s f out t}, Scope m s keys f rights →
      (Runs (guarded m cs) (exec m b) s out t ↔ Runs (guarded m cs) (exec m a) s out t)) :
    Blocks.Program m keys (b :: ss) rights where
  compute := proof.compute
  needs := proof.needs
  covered := proof.covered
  runs := by
    intro cs s f gate frame
    obtain ⟨u,ran,apart⟩ := proof.runs gate frame
    refine ⟨u,?_,apart⟩
    rw [execList] at ran ⊢
    exact (through (fun {_ _} => same frame)).mpr ran
  required := by
    intro cs s f out t frame run
    rw [execList] at run
    apply proof.required (out := out) (t := t) frame
    rw [execList]
    exact (through (fun {_ _} => same frame)).mp run

theorem read_iff (scope : Scope m s keys f rights) (bound : key ∈ keys) :
    Runs sys (eval m (.modify op (.ident key) e)) s r t ↔
      Runs sys (Flow.replaceValue m (.localVar key) op (big (f key)) (eval m e)) s r t := by
  have named : Runs sys (evaluate m (.ident key)) s (.ok (.ref (.localVar key))) s := .done
  have pinned : Runs sys (pin m (.localVar key)) s (.ok (.localVar key)) s := .done
  have read : Runs sys (Act.read m (.localVar key)) s (.ok (big (f key))) s :=
    Runs.localValue (scope.base.read key bound)
  rw [eval,evaluate,Runs.force_bind_iff,Application.next_iff named,compound,
    Application.next_iff pinned,Application.next_iff read]
  rfl

theorem eager_iff (scope : Scope m s keys f rights) (bound : key ∈ keys)
    (eager : ∀ v, shortCircuit op v = none) :
    Runs sys (eval m (.modify op (.ident key) e)) s r t ↔
      Runs sys (eval m (.assign (.ident key) (.binary op (.ident key) e))) s r t := by
  rw [read_iff scope bound,Flow.replaceValue,eager,assign_iff]
  have read : Runs sys (force m (evaluate m (.ident key))) s (.ok (big (f key))) s :=
    Runs.localValue (scope.base.read key bound)
  have eq : ∀ {a u}, Runs sys (eval m (.binary op (.ident key) e)) s a u ↔
      Runs sys (Act.bind (eval m e) (SourceConversion.binaryOp m op (big (f key)))) s a u := by
    intro a u
    rw [eval,evaluate,Runs.force_bind_iff,Application.next_iff read,Flow.combine,eager]
    rfl
  rw [through (fun {_ _} => eq),assoc]
  rfl

def eager (bound : key ∈ keys) (strict : ∀ v, shortCircuit op v = none)
    (rhs : Calculation m keys (.binary op (.ident key) e))
    (tail : Blocks.Program m keys ss rights) :
    Blocks.Program m keys (.expr (.modify op (.ident key) e) :: ss) rights := by
  apply reuse (Writes.assign bound rhs tail)
  intro cs s f out t frame
  rw [Writes.statement,exec,exec,Act.discard,Act.discard]
  exact through (fun {_ _} => eager_iff frame bound strict)

end JsProof.JSCert.FlowBridge.Modify
