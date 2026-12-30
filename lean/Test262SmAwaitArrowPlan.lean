import Test262SmAwaitArrowDispatch

/-!
Each request executes the two constructors and the two direct/indirect eval pairs for each function kind. The last successful indirect parameter declaration determines global f. A later SyntaxError cannot erase or replace that binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAwaitArrow
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open SmAwaitParams (Flavor Goal Code Legal Store)

def Request.matches (x : Request) := decide (x.inner.forces = x.both)

inductive Sequence (x : Request) (a strict : Bool) : List Job → Store → Store → Prop where
  | done : Sequence x a strict [] s s
  | next {j : Job} (run : j.Tried x a strict s)
      (tail : Sequence x a strict js (j.advance x a strict s) t) :
      Sequence x a strict (j::js) s t

theorem sequence {x : Request} {s : Store} (ready : s.Ready)
    (correct : (!(a || x.inner.forces)) = x.normal a) (strict js) :
    ∃ t, Sequence x a strict js s t := by
  induction js generalizing s with
  | nil => exact ⟨s,.done⟩
  | cons j js ih =>
    obtain ⟨t,rest⟩ := ih (Job.after ready j x a strict)
    exact ⟨t,.next ((tried_iff ready _ _ _ _).mpr correct) rest⟩

theorem Sequence.complete {s : Store} (run : Sequence x a strict js s t) (ready : s.Ready) :
    t.Ready ∧ t.heap.nodes.length = s.heap.nodes.length + js.length := by
  induction run with
  | done => exact ⟨ready,rfl⟩
  | next _ _ ih =>
    obtain ⟨valid,size⟩ := ih (Job.after ready _ _ _ _)
    exact ⟨valid,by rw [size,Job.size,List.length_cons,Nat.add_assoc,Nat.add_comm 1]⟩

theorem Sequence.each (run : Sequence x a strict js s t) (hit : j ∈ js) :
    ∃ m, j.Tried x a strict m := by
  induction run with
  | done => cases hit
  | next tried _ ih =>
    cases hit with
    | head => exact ⟨_,tried⟩
    | tail _ rest => exact ih rest

theorem Sequence.judged (run : Sequence x false strict order s t) (ready : s.Ready) :
    x.inner.forces = x.both := by
  unfold order at run
  cases run with
  | next tried _ =>
    have eq := (tried_iff ready _ _ _ _).mp tried
    unfold Request.normal at eq
    cases h : x.inner.forces <;> cases k : x.both <;>
      rw [h,k] at eq <;> first | rfl | cases eq

theorem Sequence.failure (run : Sequence x a strict js s t)
    (fails : (a || x.inner.forces) = true) : t.global = s.global := by
  induction run with
  | done => rfl
  | next _ _ ih =>
    rw [ih,Job.global,fails,Bool.not_true]
    exact ite_eq_right (fun h => Bool.false_ne_true h.2)

theorem Sequence.latest (run : Sequence x false strict order s t)
    (ok : x.inner.forces = false) : t.global = some (s.heap.nodes.length+5) := by
  unfold order at run
  cases run with | next _ tail =>
  cases tail with | next _ tail =>
  cases tail with | next _ tail =>
  cases tail with | next _ tail =>
  cases tail with | next _ tail =>
  cases tail with | next _ tail =>
  cases tail
  rw [Job.global,ok,Job.size,Job.size,Job.size,Job.size,Job.size]
  rfl

inductive Round (x : Request) (strict : Bool) : Store → Store → Prop where
  | run (ordinary : Sequence x false strict order s m)
      (asynchronous : Sequence x true strict order m t) : Round x strict s t

theorem round_iff {x : Request} {s : Store} (ready : s.Ready) (strict) :
    x.matches = true ↔ ∃ t, Round x strict s t := by
  rw [Request.matches,decide_eq_true_eq]
  constructor
  · intro same
    obtain ⟨m,ordinary⟩ := sequence (x:=x) (a:=false) ready
      (by rw [same];rfl) strict order
    obtain ⟨t,forced⟩ := sequence (x:=x) (a:=true) (ordinary.complete ready).1 rfl strict order
    exact ⟨t,.run ordinary forced⟩
  · rintro ⟨t,h⟩
    cases h with
    | run ordinary _ => exact ordinary.judged ready

def writeBack (prior : Option ObjectId) (start : Nat) (x : Request) :=
  if x.inner.forces then prior else some (start+5)

theorem Round.after (r : Round x strict s t) (ready : s.Ready) :
    t.Ready ∧ t.heap.nodes.length = s.heap.nodes.length+12 ∧
      t.global = writeBack s.global s.heap.nodes.length x := by
  cases r with
  | run first second =>
    obtain ⟨next,size⟩ := first.complete ready
    obtain ⟨ok,n⟩ := second.complete next
    refine ⟨ok,by rw [n,size];rfl,?_⟩
    rw [second.failure rfl,writeBack]
    cases h : x.inner.forces with
    | true => exact first.failure (by rw [h];rfl)
    | false => exact first.latest h

inductive RunsFrom (strict : Bool) : Program → Store → Store → Prop where
  | done : RunsFrom strict [] s s
  | next (step : Round x strict s m) (tail : RunsFrom strict xs m t) :
      RunsFrom strict (x::xs) s t

theorem runs_iff {s : Store} {xs : Program} (ready : s.Ready) (strict) :
    xs.all Request.matches = true ↔ ∃ t, RunsFrom strict xs s t := by
  induction xs generalizing s with
  | nil => exact ⟨fun _ => ⟨s,.done⟩,fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,round_iff ready strict]
    constructor
    · rintro ⟨⟨m,head⟩,ok⟩
      obtain ⟨t,rest⟩ := (ih (head.after ready).1).mp ok
      exact ⟨t,.next head rest⟩
    · rintro ⟨t,run⟩
      cases run with
      | next step tail => exact ⟨⟨_,step⟩,(ih (step.after ready).1).mpr ⟨t,tail⟩⟩

def lastFunction : Program → Nat → Option ObjectId → Option ObjectId
  | [],_,prior => prior
  | x::xs,n,prior => lastFunction xs (n+12) (writeBack prior n x)

theorem RunsFrom.after (run : RunsFrom strict xs s t) (ready : s.Ready) :
    t.heap.nodes.length = s.heap.nodes.length + xs.length*12 ∧
    t.global = lastFunction xs s.heap.nodes.length s.global := by
  induction run with
  | done => exact ⟨rfl,rfl⟩
  | next step _ ih =>
    obtain ⟨next,n,slot⟩ := step.after ready
    obtain ⟨size,last⟩ := ih next
    rw [size,last,lastFunction,n,slot,List.length_cons,Nat.succ_mul,
      Nat.add_assoc,Nat.add_comm 12]
    exact ⟨rfl,rfl⟩

end JsProof.Test262.SmAwaitArrow
