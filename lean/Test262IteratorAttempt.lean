import Test262IteratorAttemptRealm

/-!
Each numeric constructor may see an independent pair of outcomes.
The same backing block, receiver identity and expectations flow from
the first call into the second one. Both helper rosters and all four
schedules are checked. Only the initial tiny allocation and ordinary
harness append operations are assumed to succeed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load)
open TypedArrayResize (format)
open IteratorResize (Buffer Region owner)
open ArrayCallback (Method Invocation Trail)
open IteratorResizeCallback (State Memory Plan callbackId initial operations)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat)
open Assign (lengthKey indexKey)

open TypedArrayFamily (Features Family Factory Visits)

def Program.exact (p : Program) (a b : Bool) := (p.schedule a b).isSome

def Program.both (p : Program) :=
  p.ready && ((p.exact false false && p.exact false true) &&
              (p.exact true false && p.exact true true))

structure Scenario (p : Program) (e : Element) (a b : Bool) (z w : Trail State)
    (env : Assignments) (middle last : Block) : Prop where
  outcomes : Success p a b env z w
  receiver : (tracking.view e).offset % e.bytes = 0 ∧ (tracking.view e).Fits (3*e.bytes)
  sample : (p.first a).request.receiver = .object owner ∧
    (p.second a b z).request.receiver = .object owner
  firstCall : ∃ ev ∈ z.events, ∃ fn, ev.call = some fn
  nextCall : ∃ ev ∈ w.events, ∃ fn, ev.call = some fn
  shrink : Physical (p.first a) e p.setup.capacity (freshBlock e p.setup.capacity) middle
  grow : Physical (p.second a b z) e p.setup.capacity middle last

structure Callback (p : Program) (e : Element) : Prop where
  numeric : (format e).big = false
  attempts : ∀ a b, ∃ z w env middle last, Scenario p e a b z w env middle last

def All (p : Program) := ∀ a b, ∃ z w env, Success p a b env z w

structure Passed (p : Program) : Prop where
  setup : Ready p
  coverage : All p
  helper : ∀ (features : Features) enabled, features.direct = [.passthrough] ∧
    Visits (Callback p) (Family.numeric.elements enabled)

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

theorem all_iff : p.both = true ↔ Ready p ∧ All p := by
  rw [Program.both,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,ready_iff,exact_iff,exact_iff,exact_iff,exact_iff]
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

theorem checked (p : Program) (ready : p.ready = true)
    (ff : p.exact false false = true) (ft : p.exact false true = true)
    (tf : p.exact true false = true) (tt : p.exact true true = true) :
    p.both = true := by rw [Program.both,ready,ff,ft,tf,tt];rfl

theorem numeric {e} (ok : Family.numeric.contains e = true) : (format e).big = false := by
  cases e <;> first | rfl | cases ok

theorem check_iff : p.both = true ↔ Passed p := by
  rw [all_iff]
  constructor
  · rintro ⟨ready,run⟩
    refine ⟨ready,run,fun features enabled => ⟨features.only_passthrough,
      TypedArrayFamily.visits_iff.mpr ?_⟩⟩
    intro e mem
    refine ⟨numeric ((Family.numeric.admitted e enabled).mp mem).1,?_⟩
    intro first second
    obtain ⟨z,w,env,ok⟩ := run first second
    obtain ⟨middle,shrink⟩ := physical (q:=p.first first) (clear e ready.limits.1)
      (Nat.le_trans ready.limits.2.2.2.1 ready.limits.1)
    obtain ⟨last,grow⟩ := physical (q:=p.second first second z) shrink.finalBlock
      ready.limits.2.2.2.2.2
    exact ⟨z,w,env,middle,last,ok,IteratorResize.construct (Nat.zero_le 3) e,⟨rfl,rfl⟩,
      ok.shrink.invocation (Nat.le_refl _),ok.grow.invocation (ready.size ..),shrink,grow⟩
  · exact fun passed => ⟨passed.setup,passed.coverage⟩

theorem Success.unique {env env' z w z' w'}
    (one : Success p a b env z w) (other : Success p a b env' z' w') :
    env = env' ∧ z = z' ∧ w = w' := by
  have eq := Option.some.inj (one.selected.symm.trans other.selected)
  cases eq
  have same := one.shrink.unique other.shrink
  cases same
  exact ⟨rfl,rfl,one.grow.unique other.grow⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src pre source : String} {ts : Tokens} {p : Program}
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (lex : lexAll source = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,check_iff.mp checked⟩
end JsProof.Test262.IteratorAttempt
