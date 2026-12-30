import Test262GeneratorPause
import Test262GeneratorMetaGraph
import ObjectIteratorResult

/-!
The phase and suspended continuation are shared with GeneratorPause. The store is a collection count. A host collection leaves every reachable value and pending continuation intact. Unsupported arithmetic cannot fake a throw of a sentinel object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmIterationGc
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V Store key num str flag ascii unpack repack)
open GeneratorControl (Flow Trace drive Exit injected)
open YieldDelegate (Request)

inductive Op where
  | collect
  | unsupported

def host (n : Nat) : Op → Option (V × Nat)
  | .collect => some (.undef,n+1)
  | .unsupported => none

abbrev Body := Flow Op
abbrev Stage := GeneratorPause.Stage Op
abbrev State := GeneratorPause.State Op Nat

inductive Query where
  | next (v : V)
  | raise (id : Nat)
  deriving Repr, Lean.ToExpr

def Query.message : Query → Request
  | .next v => ⟨.next,v⟩
  | .raise i => ⟨.raise,.object i⟩

inductive Output where
  | result (value : V) (done : Bool)
  | thrown (value : V)
  deriving Repr, Lean.ToExpr

def resume : Stage → Query → Body
  | .start b,.next _ => b
  | .paused k,q => k q.message
  | .start _,q | .closed,q => .stop (injected q.message)

def finish (r : GeneratorControl.Receipt Op Nat) : Output × State :=
  match r.outcome with
  | .suspended v k => (.result v false,⟨.paused k,r.state⟩)
  | .stopped .normal => (.result .undef true,⟨.closed,r.state⟩)
  | .stopped (.returned v) => (.result v true,⟨.closed,r.state⟩)
  | .stopped (.thrown v) => (.thrown v,⟨.closed,r.state⟩)

def call (s : State) (q : Query) :=
  (drive host (resume s.phase q) s.store).map finish

def Step (s : State) (q : Query) (a : Output) (t : State) : Prop :=
  ∃ r, Trace host (resume s.phase q) s.store r ∧ finish r = (a,t)

theorem step_iff : call s q = some (a,t) ↔ Step s q a t := by
  unfold call Step
  constructor
  · intro ok
    cases e : drive host (resume s.phase q) s.store with
    | none => rw [e] at ok;cases ok
    | some r =>
      rw [e] at ok
      exact ⟨r,GeneratorControl.drive_sound e,Option.some.inj ok⟩
  · rintro ⟨r,tr,done⟩
    rw [tr.run]
    exact congrArg some done

theorem Step.unique (first : Step s q a t) (second : Step s q b u) : (a,t) = (b,u) :=
  Option.some.inj ((step_iff.mpr first).symm.trans (step_iff.mpr second))

theorem first_ignored (b : Body) (x y : V) (n : Nat) :
    call ⟨.start b,n⟩ (.next x) = call ⟨.start b,n⟩ (.next y) := rfl

theorem untouched (b : Body) (e n : Nat) :
    Step ⟨.start b,n⟩ (.raise e) (.thrown (.object e)) ⟨.closed,n⟩ :=
  step_iff.mp rfl

theorem done_next (n : Nat) (x : V) :
    Step ⟨.closed,n⟩ (.next x) (.result .undef true) ⟨.closed,n⟩ :=
  step_iff.mp rfl

theorem done_throw (n e : Nat) :
    Step ⟨.closed,n⟩ (.raise e) (.thrown (.object e)) ⟨.closed,n⟩ :=
  step_iff.mp rfl

theorem collection_preserves (b : Body) (n : Nat) :
    drive host (.perform .collect (fun _ => b)) n =
      (drive host b (n+1)).map (fun r => r.before .collect .undef) := by
  rw [drive]
  change (drive host b (n+1) >>= fun r => some (r.before .collect .undef)) = _
  cases drive host b (n+1) <;> rfl

-- The result pair is a projection. Any concrete store extends to a
-- fresh result whose two reads succeed at this receiver, without hooks.
def Fields {S : Type} (h : Heap S) (v : V) (done : Bool) (i : ObjectId) (t : Heap S) :=
  IteratorResult.Created h 0 v done i t ∧
  ∀ call, Get call t i IteratorResult.valueKey (.object i) 1 (.normal v,t) ∧
    Get call t i IteratorResult.doneKey (.object i) 1 (.normal (flag done),t)

theorem materialize {S : Type} (h : Heap S) (v : V) (done : Bool) :
    ∃ i t, Fields h v done i t :=
  let witness := IteratorResult.created h 0 v done
  ⟨_,_,witness,witness.reads⟩

theorem different {S : Type} {h t u : Heap S} (a : Fields h v b i t) (z : Fields t x f j u) : j ≠ i :=
  a.1.distinct z.1

def busy : Generator.Steps Unit Unit Unit Nat where
  slot _ _ := .present () .executing ()
  done _ _ := none
  start _ _ := none

theorem reentry (q : Query) (i : Nat) :
    Generator.Resumed busy () () (.object i) (.typeError,()) ∧
    (∀ hit, ¬ Generator.Valid (busy.slot ()) () (.object i) hit) ∧
    (q.message.method = .raise ∨ q.message.method = .next) := by
  refine ⟨Generator.executing (b:=()) (c:=()) rfl,?_,?_⟩
  · rintro ⟨_,_,_⟩ ⟨_,slot,live⟩
    cases slot
    exact live rfl
  · cases q
    · exact .inr rfl
    · exact .inl rfl

end JsProof.Test262.SmIterationGc
