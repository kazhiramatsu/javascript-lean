import Test262IteratorActualsWrites

/-!
Iteration reads materialized descriptors in the same heap as
writes. Validate every live parameter link at the start, at every
observable boundary and in the final state.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorActuals
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)
open IteratorIndexed (State Method initial invoke base layout move ordinary replace observe)
open Objects.Arguments (Binding visible)
open Assign (lengthKey indexKey)

def adopt (f : Frame) (s : State) := {f with state := s}

def advances (f : Frame) (keep : Bool) : Option Frame := do
  return adopt f (← move ordinary f.state keep)

theorem iterated {f keep z} (ok : advances f keep = some z) :
    z.params = f.params ∧
      ∃ i t, Indexed.Step ordinary f.state.active (i,t) ∧
        Indexed.resume25 layout f.state.active = some (i,t) ∧
        z.state = IteratorIndexed.store f.state t keep i := by
  obtain ⟨t,ran,eq⟩ := unpack ok
  cases eq
  obtain ⟨_,_,_,step,after⟩ := IteratorIndexed.moved ran
  exact ⟨rfl,_,_,step,Indexed.pure_step.mpr step,after⟩

def formal (f : Frame) (x : Formal) (d : Datum) : Option Frame := do
  guard (decide ((f.params.atName x).value = .primitive d))
  return f

def actual (f : Frame) (i : Nat) (d : Datum) : Option Frame := do
  guard (decide (Indexed.read f.heap f.receiver (indexKey i) = some (.primitive d)))
  return f

theorem actual_seen {f i d z} (ok : actual f i d = some z) :
    z = f ∧ Get getter f.heap f.receiver (indexKey i) (.object f.receiver)
      f.heap.nodes.length (.normal (.primitive d),f.heap) := by
  obtain ⟨_,yes,eq⟩ := unpack ok
  cases eq
  exact ⟨rfl,Indexed.get_data (of_decide_eq_true (guarded yes)) getter⟩

def run (f : Frame) : Command → Option Frame
  | .next keep => advances f keep
  | .assign i d => assign f i (.primitive d)
  | .resize n => resize f n
  | .named x d => named f x (.primitive d)
  | .formal x d => formal f x d
  | .actual i d => actual f i d
  | .result k d => (observe f.state k d).map (adopt f)

def execute (f : Frame) (xs : List Command) : Option Frame := do
  guard (coherent f)
  match xs with
  | [] => return f
  | cmd::rest => execute (← run f cmd) rest

inductive Steps : Frame → List Command → Frame → Prop where
  | stop : coherent f = true → Steps f [] f
  | next : coherent f = true → run f cmd = some t → Steps t rest z → Steps f (cmd::rest) z

theorem steps_iff {f xs z} : execute f xs = some z ↔ Steps f xs z := by
  constructor
  · intro ok
    induction xs generalizing f with
    | nil =>
      rw [execute] at ok
      obtain ⟨_,yes,eq⟩ := unpack ok
      cases eq
      exact .stop (guarded yes)
    | cons c cs ih =>
      rw [execute] at ok
      obtain ⟨_,yes,rest⟩ := unpack ok
      obtain ⟨_,one,rest⟩ := unpack rest
      exact .next (guarded yes) one (ih rest)
  · intro ok
    induction ok with
    | stop yes => rw [execute,yes];rfl
    | next yes first _ ih =>
      rw [execute,yes]
      exact repack (by rfl) (repack first ih)

theorem Steps.boundaries {f xs z} (ok : Steps f xs z) : coherent f = true ∧ coherent z = true := by
  induction ok with
  | stop yes => exact ⟨yes,yes⟩
  | next yes _ _ ih => exact ⟨yes,ih.2⟩

def Program.run (p : Program) : Option Frame := do execute (← setup p) p.body

def Passed (p : Program) (z : Frame) := ∃ f, setup p = some f ∧ Steps f p.body z

theorem run_iff {p : Program} {z} : p.run = some z ↔ Passed p z := by
  constructor
  · intro ok
    obtain ⟨_,made,ran⟩ := unpack ok
    exact ⟨_,made,steps_iff.mp ran⟩
  · rintro ⟨_,made,ran⟩
    exact repack made (steps_iff.mpr ran)

theorem Passed.unique {p h z} (a : Passed p h) (b : Passed p z) : h = z :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))
end JsProof.Test262.IteratorActuals
