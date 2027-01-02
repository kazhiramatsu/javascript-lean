import JModelArrayBareStop
import JModelSeries
import JModelArrayLengthVM

/-!
Assignment targets an actual Script binding. The subsequent reference
is evaluated without a base, then the already evaluated operands are
collected in order. The observed method error leaves this same heap.
Guards hold at each continuation point, including the empty suffix.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.BareArray
open Objects ArrayBare
open Flow.Linear (Code effect fetch)
open ArrayLengthVM (Run run_iff)
open Test262.GeneratorMeta (V)
open CallSequence (Target)
variable {S : Type} {e u t : TopLevel.Env} {s : Site} {mode : Bool} {k : Key}
  {xs left right : List Site} {keys : List Key}

def assign (mode : Bool) (s : Site) : Code TopLevel.Env Unit :=
  .read fun e => fetch (e.assign (.script mode) s.name (.object s.id)) fun u =>
    .write u (.done ())

theorem assign_iff :
    Flow.Runs Flow.Linear.machine (assign mode s) e () u ↔
      e.assign (.script mode) s.name (.object s.id) = some u := by
  rw [Flow.Linear.runs_iff,assign,effect]
  cases e.assign (.script mode) s.name (.object s.id) with
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
  | some y => rw [fetch,effect,effect,Option.some.injEq,Prod.mk.injEq,and_iff_right rfl,
      Option.some.injEq]

def reference (e : TopLevel.Env) (mode : Bool) (k : Key) : Code (Heap S) (Objects.Completion Target) :=
  fetch (e.read (.script mode) k) fun v => .done (.normal ⟨v,.undef⟩)

theorem reference_iff {h : Heap S} {out : Outcome S Target} :
    Run (reference e mode k) h out ↔
      CallSequence.reference (load e mode k) .undef h = some out := by
  rw [run_iff,reference,CallSequence.reference,load]
  cases e.read (.script mode) k <;> rfl

def collect (pre : List V) : List V → Code (Heap S) (Objects.Completion (List V))
  | [] => .done (.normal pre)
  | v :: vs => (Flow.Plan.done [v]).bind fun a => collect (pre ++ a) vs

theorem collect_effect (pre xs : List V) (h : Heap S) :
    effect (collect pre xs) h = CallSequence.collect h pre (xs.map operand) := by
  induction xs generalizing pre with
  | nil => rfl
  | cons v vs ih =>
    rw [collect,Flow.Linear.sequence]
    exact ih (pre ++ [v])

theorem collect_iff {h : Heap S} {pre args : List V} {out : Outcome S (List V)} :
    Run (collect pre args) h out ↔ CallSequence.Collected h pre (args.map operand) out := by
  rw [run_iff,collect_effect,CallSequence.collect_iff]

def Call (e : TopLevel.Env) (mode : Bool) (s : Site) :=
  ∀ (S : Type) (h : Heap S) (fuel : Nat), ∃ r,
    Run (reference e mode s.name) h (.normal ⟨.object s.id,r⟩,h) ∧ r = .undef ∧
    Run (collect [] s.args) h (.normal s.args,h) ∧ Rejected h r s.args fuel s.method

theorem call_iff : Call e mode s ↔ Called e mode s :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun _ => and_congr reference_iff
      (and_congr Iff.rfl (and_congr collect_iff rejected_iff))

theorem bound_iff : Call e mode s ↔ e.read (.script mode) s.name = some (.object s.id) := by
  constructor
  · intro dispatch
    obtain ⟨_,ref,rfl,_⟩ := dispatch Unit ⟨[],()⟩ 0
    rw [run_iff,reference] at ref
    cases read : e.read (.script mode) s.name with
    | none => rw [read] at ref; cases ref
    | some v =>
      rw [read] at ref
      cases ref
      rfl
  · intro get
    intro T h fuel
    refine ⟨.undef,?_,rfl,collect_iff.mpr (ArrayBare.values h [] s.args),
      rejected h s.args fuel s.method⟩
    rw [run_iff,reference,get]
    rfl

def Edge (mode : Bool) (keys : List Key) (e : TopLevel.Env) (s : Site) (u : TopLevel.Env) :=
  Flow.Runs Flow.Linear.machine (assign mode s) e () u ∧ Call u mode s ∧ Keeps u keys

def Invocations (mode : Bool) (keys : List Key) (e : TopLevel.Env) (xs : List Site) (t : TopLevel.Env) :=
  Series.Path (Edge mode keys) e xs t ∧ Keeps t keys

theorem sequence_iff : Invocations mode keys e xs t ↔ Sequence mode keys e xs t := by
  induction xs generalizing e with
  | nil =>
    rw [Invocations,Series.empty]
    constructor
    · rintro ⟨rfl,kept⟩; exact .done kept
    · intro steps
      cases steps with
      | done final => exact ⟨rfl,final⟩
  | cons s xs ih =>
    rw [Invocations,Series.cons]
    constructor
    · rintro ⟨⟨mid,⟨set,invoked,kept⟩,more⟩,final⟩
      exact .next (assign_iff.mp set) (call_iff.mp invoked) kept (ih.mp ⟨more,final⟩)
    · intro steps
      cases steps with
      | next set invoked kept more =>
        obtain ⟨tail,final⟩ := ih.mpr more
        exact ⟨⟨_,⟨assign_iff.mpr set,call_iff.mpr invoked,kept⟩,tail⟩,final⟩

theorem at_call (ran : Invocations mode keys e (left ++ s::right) t) (h : Heap S) (n : Nat) :
    ∃ mid next, Series.Path (Edge mode keys) e left mid ∧
      Flow.Runs Flow.Linear.machine (assign mode s) mid () next ∧
      Run (reference next mode s.name) h (.normal ⟨.object s.id,.undef⟩,h) ∧
      Run (collect [] s.args) h (.normal s.args,h) ∧ Rejected h .undef s.args n s.method ∧
      Keeps next keys ∧ Invocations mode keys next right t := by
  obtain ⟨mid,prior,tail⟩ := Series.split.mp ran.1
  obtain ⟨next,⟨set,invoke,kept⟩,after⟩ := Series.cons.mp tail
  obtain ⟨_,ref,rfl,args,stop⟩ := invoke _ h n
  exact ⟨mid,next,prior,set,ref,args,stop,kept,after,ran.2⟩

end JsProof.JSCert.Registered.BareArray
