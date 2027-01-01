import FlowModuleNamespaceTerm

/-!
Each key and each assertion in its loop body is visited in order.
Stop at the first failed assertion. Each repeated freeze operation
starts in the unchanged namespace and must produce the expected error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleNamespaceComposition
open ModuleNamespace (World Item Term Action Assertion)
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open ModuleNamespace (Iteration Key Path)

def scan {α : Type} (test : α → Code Bool) : List α → Code Bool
  | [] => .done true
  | x :: xs => (test x).bind fun ok => if ok then scan test xs else .done false

theorem scan_eq {α : Type} {test : α → Code Bool} {eval : α → Option Bool} {s : World}
    (step : ∀ a, effect (test a) s = (eval a).map (fun b => (b,s))) (xs : List α) :
    effect (scan test xs) s = (ModuleNamespace.every eval xs).map (fun b => (b,s)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [scan,Flow.Linear.sequence,step,ModuleNamespace.every]
    rcases eval x with _|(_|_)
    · rfl
    · rfl
    · exact ih

def enumerate (db : Modules.Table) (owner : String) (items : List Key)
    (body : List Iteration) : Code Unit :=
  let test := fun k a => query fun s => ModuleNamespace.compareKey db s owner k a
  (scan (fun k => scan (test k) body) items).bind fun ok =>
    insist ok (record fun s => {s with checks := s.checks + items.length * body.length})

theorem enumerate_eq (db : Modules.Table) (owner : String) (items : List Key)
    (body : List Iteration) (s : World) :
    effect (enumerate db owner items body) s =
      (ModuleNamespace.iterations db s owner items body).map (Prod.mk ()) := by
  let test := fun k a => query fun s => ModuleNamespace.compareKey db s owner k a
  let value := fun k => ModuleNamespace.every (ModuleNamespace.compareKey db s owner k) body
  have perKey : ∀ k, effect (scan (test k) body) s = (value k).map (fun b => (b,s)) :=
    fun k => scan_eq (eval := ModuleNamespace.compareKey db s owner k)
      (fun a => query_eq (fun w => ModuleNamespace.compareKey db w owner k a) s) body
  unfold enumerate ModuleNamespace.iterations
  dsimp only
  rw [Flow.Linear.sequence,scan_eq (eval := value) perKey]
  rcases ModuleNamespace.every value items with _|(_|_) <;> rfl

def attempt (db : Modules.Table) (m : String) (e : Runtime.Error) : Nat → Code Nat
  | 0 => .done 0
  | n+1 =>
    (query fun s => ModuleNamespace.freeze db s.locals m).bind fun
      | .ok _ => .blocked "expected freeze failure"
      | .error actual => insist (actual == e) <|
        (attempt db m e n).bind fun count => .done (count + 1)

theorem attempt_eq (db : Modules.Table) (m : String) (e : Runtime.Error)
    (s : World) (n : Nat) :
    effect (attempt db m e n) s =
      (ModuleNamespace.attempt db s.locals m e n).map (fun k => (k,s)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [attempt,after_query,ModuleNamespace.attempt]
    cases ModuleNamespace.freeze db s.locals m with
    | none => rfl
    | some result =>
      cases result with
      | ok => rfl
      | error actual =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        cases actual == e with
        | false => rfl
        | true =>
          rw [insist,ite_eq_left rfl,Flow.Linear.sequence,ih]
          dsimp only [guard]
          cases ModuleNamespace.attempt db s.locals m e n <;> rfl

def retry (db : Modules.Table) (owner x : String) (start extra : Nat) (p : Path)
    (e : Runtime.Error) : Code Unit :=
  (query fun s => ModuleNamespace.collection s owner x).bind fun values =>
    (query fun s => ModuleNamespace.target db s owner p).bind fun m =>
      let limit := values.length + extra
      insist (start ≤ 4096 && limit ≤ 4096) <|
        (attempt db m e (limit-start)).bind fun count =>
          record fun s => {s with checks := s.checks + count}

theorem retry_eq (db : Modules.Table) (owner x : String) (start extra : Nat)
    (p : Path) (e : Runtime.Error) (s : World) :
    effect (retry db owner x start extra p e) s =
      (ModuleNamespace.repeatFreeze db s owner x start extra p e).map (Prod.mk ()) := by
  rw [retry,after_query,ModuleNamespace.repeatFreeze]
  cases ModuleNamespace.collection s owner x with
  | none => rfl
  | some xs =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [after_query]
    cases ModuleNamespace.target db s owner p with
    | none => rfl
    | some m =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      cases (start ≤ 4096 && xs.length + extra ≤ 4096) with
      | false => rfl
      | true =>
        rw [insist,ite_eq_left rfl,Flow.Linear.sequence,attempt_eq]
        dsimp only [guard]
        cases ModuleNamespace.attempt db s.locals m e (xs.length + extra - start) <;> rfl

end JsProof.Test262.ModuleNamespaceComposition
