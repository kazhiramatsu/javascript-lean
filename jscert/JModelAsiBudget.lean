import JModelAsiForward

/-!
Every successful body has one bound after which all larger evaluator
budgets agree. Keep the nesting budget distinct from the remaining
iterations of the current loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.AsiMachine
open Test262 Test262.Asi
open Values (Datum)
open Flow (Plan)

variable {s t u : Asi.Scope} {p : Asi.Stmt} {c : Asi.Completion}
  {g : Body} {v : Datum} {b : Bool} {q : Head}

def iterate (g : Body) (fuel rounds : Nat) (b : Bool) (v : Datum) :=
  (g.instance (Asi.evaluate fuel g.stmt)).spin rounds b v

def Stable (q : Head) (s : Asi.Scope) (c : Asi.Completion) (t : Asi.Scope) :=
  ∃ n, ∀ fuel, n ≤ fuel → ∀ rounds, n ≤ rounds →
    iterate q.code fuel rounds q.before q.previous s = some (c,t)

def Eventually (p : Asi.Stmt) (s : Asi.Scope) (c : Asi.Completion) (t : Asi.Scope) :=
  ∃ n, ∀ fuel, n ≤ fuel → Asi.evaluate fuel p s = some (c,t)

abbrev Allows {A : Type} (x : Task A) := RequestLayer.Allows Stable x

theorem seen {A : Type} {op : Asi.Eval A} {a : A} :
    Allows (eval op) s a t ↔ op s = some (a,t) :=
  RequestLayer.action

theorem requested :
    Allows (g.enter b v) s c t ↔ Stable ⟨g,b,v⟩ s c t :=
  RequestLayer.send

theorem sequence_ok {a d : Asi.Stmt}
    (left : ∀ {s t r}, Allows (compile a) s r t → Eventually a s r t)
    (right : ∀ {s t r}, Allows (compile d) s r t → Eventually d s r t)
    (ok : Allows (compile (.sequence a d)) s c t) : Eventually (.sequence a d) s c t := by
  rw [compile,sequence] at ok
  unfold Eventually
  obtain ⟨first,u,step,rest⟩ := RequestLayer.bind.mp ok
  obtain ⟨n,pre⟩ := left step
  split at rest
  next stop =>
    rw [RequestLayer.Allows] at rest
    obtain ⟨rfl,rfl⟩ := rest
    exact ⟨n,fun fuel ge => Asi.stopped (pre fuel ge) stop _⟩
  next good =>
    obtain ⟨last,z,second,done⟩ := RequestLayer.bind.mp rest
    rw [RequestLayer.Allows] at done
    obtain ⟨rfl,rfl⟩ := done
    obtain ⟨m,post⟩ := right second
    refine ⟨max n m,?_⟩
    intro fuel ge
    change Asi.append (Asi.evaluate fuel a) (Asi.evaluate fuel d) s = _
    have start := pre fuel (Nat.le_trans (Nat.le_max_left n m) ge)
    have tail := post fuel (Nat.le_trans (Nat.le_max_right n m) ge)
    rw [Asi.append,start]
    dsimp only [Bind.bind,Option.bind]
    rw [ite_eq_right good,tail]
    rfl

theorem choose_ok {cond : Asi.Expr} {a d : Asi.Stmt}
    (yes : ∀ {s t r}, Allows (compile a) s r t → Eventually a s r t)
    (no : ∀ {s t r}, Allows (compile d) s r t → Eventually d s r t)
    (ok : Allows (compile (.choose cond a d)) s c t) : Eventually (.choose cond a d) s c t := by
  rw [compile,choose] at ok
  obtain ⟨value,u,tested,rest⟩ := RequestLayer.bind.mp ok
  obtain ⟨out,z,run,done⟩ := RequestLayer.bind.mp rest
  rw [RequestLayer.Allows] at done
  obtain ⟨rfl,rfl⟩ := done
  have active : Eventually (if value.truth then a else d) u out z := by
    cases eq : value.truth <;> rw [eq] at run
    · exact no run
    · exact yes run
  obtain ⟨n,regular⟩ := active
  refine ⟨n,?_⟩
  intro fuel ge
  change Asi.choose cond (Asi.evaluate fuel a) (Asi.evaluate fuel d) s = _
  rw [Asi.choose,seen.mp tested]
  dsimp only [Bind.bind,Option.bind]
  have same : (if value.truth then Asi.evaluate fuel a else Asi.evaluate fuel d) =
      Asi.evaluate fuel (if value.truth then a else d) := by split <;> rfl
  rw [same,regular fuel ge]
  rfl

end JsProof.JSCert.Registered.AsiMachine
