import Test262DateClipEval

/-!
Carry method identities through all the allocations and writes. The
declarations are evaluated once, in order, and cannot alias either
mutable variable. Every accepted script contains at least one trial.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateClip
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open GeneratorMeta (unpack guarded)
open DateTable (Table)
open DateStatic (Ready)
open DateWhole (Tokens lexAll)

def run (env : DateExpr.Env) : List Row → Option Unit
  | [] => some ()
  | q::qs => do trial env q; run env qs

inductive Sequence (env : DateExpr.Env) (r : Table) (fn : ObjectId) :
    World S → List Row → World S → Prop where
  | done : Sequence env r fn w [] w
  | next : Action env r fn w q a → Sequence env r fn a qs t → Sequence env r fn w (q::qs) t

theorem sequence {S} {r : Table} {fn : ObjectId} {w : World S} {env qs}
    (pre : Ready r fn w) (ok : run env qs = some ()) :
    ∃ t, Sequence env r fn w qs t ∧ Ready r fn t := by
  induction qs generalizing w with
  | nil => exact ⟨_,.done,pre⟩
  | cons q qs ih =>
    rw [run] at ok
    obtain ⟨⟨⟩,step,rest⟩ := unpack ok
    obtain ⟨a,act,ra⟩ := action pre step
    obtain ⟨t,path,rt⟩ := ih ra rest
    exact ⟨t,.next act path,rt⟩

def evaluate (p : Program) : Option Unit := do
  let env ← DateExpr.declare [] p.decls
  guard ((DateExpr.lookup env "date").isNone && (DateExpr.lookup env "returnValue").isNone)
  run env (p.first :: p.rest)

def check (p : Program) := decide (evaluate p = some ())

def Executed (p : Program) (r : Table) (fn : ObjectId) (w : World S) : Prop :=
  ∃ env t, DateExpr.Declared [] p.decls env ∧
    (DateExpr.lookup env "date").isNone = true ∧
    (DateExpr.lookup env "returnValue").isNone = true ∧
    Sequence env r fn w (p.first :: p.rest) t ∧ Ready r fn t

def Verified (p : Program) :=
  ∀ (S : Type) (r : Table) (fn : ObjectId) (w : World S), Ready r fn w → Executed p r fn w

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  rw [check,decide_eq_true_eq,evaluate] at ok
  obtain ⟨env,vars,ok⟩ := unpack ok
  obtain ⟨_,free,steps⟩ := unpack ok
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (guarded free)
  intro S r fn w pre
  obtain ⟨t,path,rt⟩ := sequence pre steps
  exact ⟨env,t,DateExpr.declared vars,a,b,path,rt⟩

theorem realized {p : Program} (ok : Verified p) :
    ∃ r fn, ∃ w : World Unit, Ready r fn w ∧ Executed p r fn w :=
  ⟨_,_,_,DateStatic.Example.ready (),ok _ _ _ _ (DateStatic.Example.ready ())⟩

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.DateClip
