import Test262ModuleSourceRefusalLoad

/-!
For each of the three ordinary dynamic imports, its own handler sees
an ordinary host error. A syntax error or successful fulfillment would
take the throwing branch. The next import is inside the await resumption.
The host can reject either before or after subscription at every site.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSourceRefusal

inductive Action where
  | catchHost (index target : Nat)
  | resume (index : Nat)
  | done (target : Nat)
  deriving Repr

abbrev Engine := Async.State Action

structure Timing where
  first : Bool
  second : Bool
  third : Bool

structure Journal where
  engine : Engine
  calls : List Nat := []
  caught : List Nat := []
  resumed : List Nat := []
  reports : Nat := 0
  deriving Repr

def allowed : Status → Bool
  | .denied _ => true
  | .syntaxError | .linked => false

theorem allowed_iff (r : Status) : allowed r = true ↔ ∃ id, r = .denied id := by
  cases r with
  | denied id => exact ⟨fun _ => ⟨id,rfl⟩,fun _ => rfl⟩
  | syntaxError | linked =>
    constructor
    · intro h; contradiction
    · rintro ⟨_,h⟩; cases h

namespace Queue
open ModuleSourceAwait (completed)

def error (index : Nat) : Async.Outcome := .rejected (.object index)

def issue (s : Journal) (index : Nat) (early : Bool) : Option Journal := do
  let source := s.engine.fresh
  let result := source + 1
  let e := s.engine.alloc
  let e ← if early then e.settle source (error index) else pure e
  let e ← e.alloc.subscribe source (.catchHost index result)
  let e ← e.subscribe result (.resume index)
  let e ← if early then pure e else e.settle source (error index)
  return {s with engine:=e,calls:=s.calls ++ [index]}

def start (t : Timing) : Option Journal := do
  let e : Engine := {}
  let s ← issue {engine:=e.alloc} 0 t.first
  return {s with engine:=← s.engine.alloc.subscribe 0 (.done s.engine.fresh)}

def step (t : Timing) (s : Journal) : Option Journal := do
  let (a,result) :: tail := s.engine.queue | none
  let e := {s.engine with queue:=tail}
  match a with
  | .catchHost index target =>
    guard (result == error index)
    return {s with engine:=← e.settle target completed,caught:=s.caught ++ [index]}
  | .resume index =>
    guard (result == completed)
    let s := {s with engine:=e,resumed:=s.resumed ++ [index]}
    match index with
    | 0 => issue s 1 t.second
    | 1 => issue s 2 t.third
    | 2 => return {s with engine:=← e.settle 0 completed}
    | _ => none
  | .done target =>
    guard (result == completed)
    return {s with engine:=← e.settle target completed,reports:=s.reports+1}

def run (t : Timing) : Nat → Journal → Option Journal
  | 0,s => some s
  | n+1,s => (step t s).bind (run t n)

inductive Steps (t : Timing) : Nat → Journal → Journal → Prop where
  | stop : Steps t 0 s s
  | next : step t s = some u → Steps t n u v → Steps t (n+1) s v

theorem steps {t s n v} (h : run t n s = some v) : Steps t n s v := by
  induction n generalizing s with
  | zero => cases h; exact .stop
  | succ n ih =>
    obtain ⟨u,one,tail⟩ := Objects.Assign.bind_some_iff.mp h
    exact .next one (ih tail)

theorem Steps.unique {t s n v u} (a : Steps t n s v) (b : Steps t n s u) : u = v := by
  induction a with
  | stop => cases b; rfl
  | next one _ ih =>
    cases b with
    | next two tail =>
      cases Option.some.inj (two.symm.trans one)
      exact ih tail

structure Finished (s : Journal) : Prop where
  invoked : s.calls = [0,1,2]
  handled : s.caught = [0,1,2]
  resumed : s.resumed = [0,1,2]
  reported : s.reports = 1
  arguments : s.engine.lookup 1 = some (.settled (error 0)) ∧
    s.engine.lookup 4 = some (.settled (error 1)) ∧ s.engine.lookup 6 = some (.settled (error 2))
  done : s.engine.lookup 0 = some (.settled completed)
  empty : s.engine.queue = [] ∧ s.engine.unhandled = []

def Success (t : Timing) := ∃ first last, start t = some first ∧ Steps t 7 first last ∧ Finished last

theorem succeeds (t : Timing) : Success t := by
  let first := (start t).getD {engine:={}}
  let last := (run t 7 first).getD {engine:={}}
  refine ⟨first,last,?_,steps ?_,?_⟩
  · obtain ⟨a,b,c⟩ := t
    cases a <;> rfl
  · obtain ⟨a,b,c⟩ := t
    cases a <;> cases b <;> cases c <;> rfl
  · obtain ⟨a,b,c⟩ := t
    cases a <;> cases b <;> cases c <;> exact ⟨rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

end Queue
end JsProof.Test262.ModuleSourceRefusal
