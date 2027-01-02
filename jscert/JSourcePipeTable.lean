import JSourcePipeSource

/-!
The local names f, f_, f__, … are injective. Each module row keeps
the parsed parameters and body. Its contract keeps the original
precondition and postcondition. Only the lookup name changes.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Pipe
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {ps qs : List Package} {p : Package} {i j n : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {subject v : Flow.Val}

def label (i : Nat) := String.ofList ('f' :: List.replicate i '_')

theorem label_inj : label i = label j ↔ i = j := by
  constructor
  · intro eq
    have same := congrArg String.length eq
    simpa [label] using same
  · exact congrArg label

def decl (i : Nat) (p : Package) : Flow.Decl :=
  {Param.decl p.cmds with name := label i}

def contract (i : Nat) (p : Package) : Flow.Contract :=
  {Param.contract (Param.form p.cmds) with name := label i}

def functions : Nat → List Package → Flow.Module
  | _, [] => []
  | i, p :: ps => decl i p :: functions (i+1) ps

def contracts : Nat → List Package → Flow.Contracts
  | _, [] => []
  | i, p :: ps => contract i p :: contracts (i+1) ps

theorem names (ps : List Package) (i : Nat) :
    (functions i ps).map Flow.Decl.name = (contracts i ps).map Flow.Contract.name := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih => rw [functions,contracts,List.map_cons,List.map_cons,ih]; rfl

theorem positions (ps : List Package) (i : Nat) :
    (functions i ps).map Flow.Decl.name = (List.range' i ps.length).map label := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih => rw [functions,List.map_cons,ih]; rfl

theorem distinct (ps : List Package) (i : Nat) :
    ((contracts i ps).map Flow.Contract.name).Nodup := by
  rw [← names,positions]
  exact (List.nodup_range' 1).map label (fun _ _ ne eq => ne (label_inj.mp eq))

theorem resolve_at (got : ps[j]? = some p) (i n : Nat) :
    Flow.Module.address (label (i+j)) (functions i ps) n = some (n+j) := by
  induction ps generalizing i n j with
  | nil => cases got
  | cons head tail ih =>
    rw [functions,Flow.Module.address.eq_2]
    change (if label i == label (i+j) then some n else _) = _
    cases j with
    | zero => simp
    | succ j =>
      rw [ite_eq_right (fun eq => show False from by
        have h := label_inj.mp (eq_of_beq eq)
        omega)]
      rw [show i + j.succ = i + 1 + j by omega,show n + j.succ = n + 1 + j by omega]
      exact ih (by simpa using got) _ _

theorem rows (got : ps[j]? = some p) (i : Nat) :
    Flow.Module.entryAt (functions i ps) j = some (decl (i+j) p) ∧
      Flow.Module.entryAt (contracts i ps) j = some (contract (i+j) p) := by
  induction ps generalizing i j with
  | nil => cases got
  | cons head tail ih =>
    cases j with
    | zero =>
      have eq : head = p := Option.some.inj got
      subst head
      exact ⟨rfl,rfl⟩
    | succ j =>
      rw [functions,contracts,Flow.Module.entryAt.eq_3,Flow.Module.entryAt.eq_3,
        show i + j.succ = i + 1 + j by omega]
      exact ih (by simpa using got) _

structure Row (m : Flow.Module) (cs : Flow.Contracts) (i : Nat) (p : Package) : Prop where
  name : Flow.Module.resolve m (label i) = some (i+1)
  code : Flow.Module.functionAt m (i+1) = some (decl i p)
  spec : Flow.contractAt cs (i+1) = some (contract i p)

def Linked (m : Flow.Module) (cs : Flow.Contracts) (i : Nat) (ps : List Package) :=
  ∀ {j p}, ps[j]? = some p → Row m cs (i+j) p

theorem linked (ps : List Package) : Linked (functions 0 ps) (contracts 0 ps) 0 ps := by
  intro j p got
  obtain ⟨code,spec⟩ := rows got 0
  have name := resolve_at got 0 1
  rw [Nat.add_comm 1] at name
  rw [Nat.zero_add] at name code spec ⊢
  exact ⟨name,code,spec⟩

theorem Linked.tail (h : Linked m cs i (p :: ps)) : Linked m cs (i+1) ps := by
  intro j q got
  rw [show i + 1 + j = i + (j+1) by omega]
  exact h (by simpa using got)

end JsProof.JSCert.Source.Pipe

#print axioms JsProof.JSCert.Source.Pipe.label_inj
#print axioms JsProof.JSCert.Source.Pipe.names
#print axioms JsProof.JSCert.Source.Pipe.positions
#print axioms JsProof.JSCert.Source.Pipe.distinct
#print axioms JsProof.JSCert.Source.Pipe.resolve_at
#print axioms JsProof.JSCert.Source.Pipe.rows
#print axioms JsProof.JSCert.Source.Pipe.linked
#print axioms JsProof.JSCert.Source.Pipe.Linked.tail
