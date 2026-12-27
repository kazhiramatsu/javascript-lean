import Test262ModuleOrderJobs

/-!
The evidence binds the Module sources, static links, requested imports,
FIFO execution and terminal report. A failed comparison leaves exactly
one rejected assertion promise and no successful completion signal.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleOrder
open Values

open Objects
open ModuleTree (allowed)

def resultAt (t : World) (k : Cap) (r : Async.Outcome) : Bool :=
  match t.id k with
  | none => false
  | some i =>
    match t.engine.lookup i with
    | some (.settled actual) => decide (actual = r)
    | _ => false

def completion (p : Program) : Completion :=
  if p.rejects then .abrupt startedArray else .normal

def settled (p : Program) (t : World) : Bool :=
  let r := (completion p).result
  resultAt t .execution r && resultAt t (.top .leaf) r && resultAt t (.top .parent) r &&
    resultAt t (.finalized .leaf) (published .leaf r) &&
    resultAt t (.finalized .parent) (published .parent r) &&
    resultAt t (.caught .leaf) (recovered (published .leaf r)) &&
    resultAt t (.caught .parent) (recovered (published .parent r)) &&
    resultAt t .starts (.fulfilled startedArray) && resultAt t .imports (.fulfilled importsArray)

def expectedLog (ed : Edition) (p : Program) : List Text :=
  (calls ed (completion p) [Side.leaf,.parent]).map fun s => (s.branch p).label

def unhandled (t : World) (ok : Bool) :=
  if ok then t.engine.unhandled.isEmpty
  else match t.id .report with
    | some n => decide (t.engine.unhandled = [n])
    | none => false

def verified (ed : Edition) (p : Program) (ok : Bool) (t : World) :=
  t.engine.queue.isEmpty && settled p t &&
  decide (t.requests = [p.leaf.request,p.parent.request]) &&
  decide (t.log = expectedLog ed p) && decide (decide (t.log = p.expected) = ok) &&
  decide (t.checks = [ok]) && decide (t.reports = if ok then 1 else 0) &&
  resultAt t .report (if ok then unitResult else .rejected (.testError 0)) && unhandled t ok

structure Observed (ed : Edition) (p : Program) (ok : Bool) (t : World) : Prop where
  idle : t.engine.queue = []
  outcomes : settled p t = true
  requests : t.requests = [p.leaf.request,p.parent.request]
  log : t.log = expectedLog ed p
  agrees : decide (t.log = p.expected) = ok
  once : t.checks = [ok]
  reports : t.reports = if ok then 1 else 0
  assertion : resultAt t .report (if ok then unitResult else .rejected (.testError 0)) = true
  tracker : unhandled t ok = true

theorem observed {ed p ok t} (h : verified ed p ok t = true) : Observed ed p ok t := by
  simp only [verified,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨idle,outcomes⟩,req⟩,log⟩,agree⟩,once⟩,reports⟩,assertion⟩,tracker⟩ := h
  exact ⟨idle,outcomes,req,log,agree,once,reports,assertion,tracker⟩

theorem Observed.success {ed p t} (h : Observed ed p true t) :
    t.log = p.expected ∧ t.reports = 1 ∧ t.engine.unhandled = [] :=
  ⟨of_decide_eq_true h.agrees,h.reports,List.isEmpty_iff.mp h.tracker⟩

theorem Observed.mismatch {ed p t} (h : Observed ed p false t) :
    t.log ≠ p.expected ∧ t.reports = 0 ∧
    ∃ n, t.id .report = some n ∧ t.engine.unhandled = [n] := by
  have tr := h.tracker
  unfold unhandled at tr
  refine ⟨of_decide_eq_false h.agrees,h.reports,?_⟩
  cases found : t.id .report with
  | none => rw [found] at tr; contradiction
  | some n => rw [found] at tr; exact ⟨n,rfl,of_decide_eq_true tr⟩

structure Run (ed : Edition) (p : Setup) (t : World) : Prop where
  execution : ∃ first, launch p = some first ∧ Drives ed p first t

theorem Run.unique {ed p s t} (a : Run ed p s) (b : Run ed p t) : s = t := by
  obtain ⟨first,start,x⟩ := a.execution
  obtain ⟨second,beginning,y⟩ := b.execution
  cases Option.some.inj (start.symm.trans beginning)
  exact x.unique y

def run (ed : Edition) (p : Setup) : Option World := do
  drive ed p 48 (← launch p)

def replay (ed : Edition) (p : Setup) (ok : Bool) : Bool :=
  (run ed p).any (verified ed p.code ok)

theorem replayed {ed p ok} (h : replay ed p ok = true) :
    ∃ t, Run ed p t ∧ Observed ed p.code ok t := by
  unfold replay at h
  cases exec : run ed p with
  | none => rw [exec] at h; contradiction
  | some t =>
    rw [exec] at h
    unfold run at exec
    obtain ⟨first,start,rest⟩ := Assign.bind_some_iff.mp exec
    exact ⟨t,⟨first,start,driven rest⟩,observed h⟩

def decode (input : List Modules.File) : Option Setup := do
  let root :: others ← Read.files input | none
  link root others

def Prepared (input : List Modules.File) (p : Setup) : Prop :=
  ∃ root others, Reads input (root :: others) ∧ Linked root others p

theorem prepared {input p} (h : decode input = some p) : Prepared input p := by
  unfold decode at h
  obtain ⟨g,parse,h⟩ := Assign.bind_some_iff.mp h
  cases g with
  | nil => contradiction
  | cons root others => exact ⟨root,others,reads parse,linked h⟩

-- Both editions share the original graph, parsed bindings and labels.
-- The second lane is an edition diagnostic. It earns no ES2025 credit.
def check (diagnostic : Bool) (input : List Modules.File) : Bool :=
  (decode input).any fun p =>
    decide (p.code.rejects = diagnostic) && replay .es2025 p (!diagnostic) &&
      replay .es2026 p true

def Evidence (diagnostic : Bool) (input : List Modules.File) : Prop :=
  ∃ p, Prepared input p ∧ p.code.rejects = diagnostic ∧
    (∃ t, Run .es2025 p t ∧ Observed .es2025 p.code (!diagnostic) t) ∧
    (∃ u, Run .es2026 p u ∧ Observed .es2026 p.code true u)

theorem sound {diagnostic input} (h : check diagnostic input = true) :
    Evidence diagnostic input := by
  unfold check at h
  cases parsed : decode input with
  | none => rw [parsed] at h; contradiction
  | some p =>
    rw [parsed] at h
    change (decide (p.code.rejects = diagnostic) && replay .es2025 p (!diagnostic) &&
      replay .es2026 p true) = true at h
    obtain ⟨both,current⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨mode,prev⟩ := (Bool.and_eq_true _ _).mp both
    exact ⟨p,prepared parsed,of_decide_eq_true mode,replayed prev,replayed current⟩

theorem difference {input} (h : Evidence true input) :
    ∃ p t u, Prepared input p ∧ p.code.rejects = true ∧
      Run .es2025 p t ∧ Run .es2026 p u ∧
      t.log = [p.code.parent.label,p.code.leaf.label] ∧
      u.log = [p.code.leaf.label,p.code.parent.label] ∧
      t.log ≠ u.log ∧ t.reports = 0 ∧ u.reports = 1 := by
  obtain ⟨p,src,fail,⟨t,rt,ot⟩,u,ru,ou⟩ := h
  obtain ⟨miss,zero,_⟩ := ot.mismatch
  obtain ⟨ok,one,_⟩ := ou.success
  refine ⟨p,t,u,src,fail,rt,ru,?_,?_,fun eq => miss (eq.trans ok),zero,one⟩
  · rw [ot.log,expectedLog,completion,fail]
    rfl
  · rw [ou.log,expectedLog,completion,fail]
    rfl

end JsProof.Test262.ModuleOrder
