import Test262TypedRABAttemptTrace

/-!
Quantify independently over all four resource schedules for every
constructor in the numeric family. Each resize may either allocate the
replacement backing store or fail before committing any change.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat)
open IteratorAttempt (Frame Call Attempt Answer Check Leaf Vector Assertions)
open TypedArrayFamily (Family Features)
open IteratorAttempt (tracking freshBlock Clear Physical phase indexArg)
open IteratorResizeCallback (concrete)
open TypedArrays.Callback (Plan Traversal)
open TypedArrayIndex (converted exactCell Filled)
open TypedSpeciesDefault (fresh fresh_length)
open IteratorAttempt (Ready)
open TypedRABCallback (Creates creates validated)

def Program.exact (p : Program) (a b : Bool) := (p.schedule a b).isSome

def Program.both (p : Program) :=
  p.ready && ((p.exact false false && p.exact false true) &&
              (p.exact true false && p.exact true true))

structure Callback (p : Program) (e : Element) : Prop where
  numeric : (format e).big = false
  classifier : ∀ half, e ∈ Family.numeric.elements half →
    (floating e = true ↔ e ∈ TypedArrayFamily.floats half)
  attempts : ∀ a b, ∃ z w env middle last, Scenario p e a b z w env middle last

def All (p : Program) := ∀ a b, ∃ z w env, Success p a b env z w

structure Passed (p : Program) : Prop where
  setup : Ready p.core
  coverage : All p
  helper : ∀ (features : Features) enabled, features.direct = [.passthrough] ∧
    TypedArrayFamily.Visits (Callback p) (Family.numeric.elements enabled)

variable {p : Program} {a b : Bool}

theorem exact_iff : p.exact a b = true ↔ ∃ z w env, Success p a b env z w := by
  rw [Program.exact]
  constructor
  · intro ok
    cases hit : p.schedule a b with
    | none => rw [hit] at ok;cases ok
    | some pair =>
      cases pair with
      | mk z w => exact ⟨z,w,schedule_iff.mp hit⟩
  · rintro ⟨z,w,results⟩
    rw [schedule_iff.mpr results];rfl

theorem all_iff : p.both = true ↔ Ready p.core ∧ All p := by
  rw [Program.both,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,Program.ready,IteratorAttempt.ready_iff,exact_iff,exact_iff,exact_iff,exact_iff]
  constructor
  · rintro ⟨ready,⟨a,b⟩,c,d⟩
    refine ⟨ready,?_⟩
    intro x y
    cases x <;> cases y
    · exact a
    · exact b
    · exact c
    · exact d
  · rintro ⟨ready,run⟩
    exact ⟨ready,⟨run _ _,run _ _⟩,run _ _,run _ _⟩

theorem combined (p : Program) (ready : p.ready = true)
    (ff : p.exact false false = true) (ft : p.exact false true = true)
    (tf : p.exact true false = true) (tt : p.exact true true = true) :
    p.both = true := by rw [Program.both,ready,ff,ft,tf,tt];rfl


theorem Scenario.all_calls {e z w env middle last} (ready : Ready p.core)
    (scenario : Scenario p e a b z w env middle last) :
    (z.events ≠ [] ∧ ∀ ev ∈ z.events, ∃ fn, ev.call = some fn) ∧
    (w.events ≠ [] ∧ ∀ ev ∈ w.events, ∃ fn, ev.call = some fn) :=
  ⟨(invoked_all (Nat.le_refl 3) scenario.outcomes.shrink).2,
   (invoked_all (ready.size ..) scenario.outcomes.grow).2⟩

theorem check_iff : p.both = true ↔ Passed p := by
  rw [all_iff]
  constructor
  · rintro ⟨ready,run⟩
    refine ⟨ready,run,fun features enabled => ⟨features.only_passthrough,
      TypedArrayFamily.visits_iff.mpr ?_⟩⟩
    intro e mem
    have num := IteratorAttempt.numeric ((Family.numeric.admitted e enabled).mp mem).1
    refine ⟨num,fun _ covered => helper covered,?_⟩
    intro first second
    obtain ⟨z,w,env,ok⟩ := run first second
    exact ⟨z,w,env,scenario ready num ok⟩
  · exact fun passed => ⟨passed.setup,passed.coverage⟩

def verify := Program.both

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header source : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ source) (comment : headerOK header = true)
    (lex : lexAll source = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,check_iff.mp checked⟩
end JsProof.Test262.TypedRABAttempt
