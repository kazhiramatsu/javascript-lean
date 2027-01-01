import FlowCounterEmbed

/-!
The Script counter is declared, observed uninitialized as undefined and
assigned. Each later guard reads the current Number before comparison.
The postfix update checks the finite binary64 addition before assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Flow.Counter
open Objects
open TopLevel (Env)
open Objects.CountedLoop (value Increment)
variable {S W A B : Type} {s t u : S} {a : A} {b : B}
  {e f d : Env} {strict : Bool} {k : Key} {i n m limit : Nat}

def edit (change : Env → Option Env) : Code Env Unit :=
  .read fun env =>
    match change env with
    | none => .blocked "global counter update failed"
    | some next => .write next (.done ())

theorem edit_iff {change : Env → Option Env} :
    Trace (edit change) e () f ↔ change e = some f := by
  rw [trace_iff,edit,Runs.read_iff]
  cases change e with
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
  | some after => rw [Runs.write_iff,Runs.done_iff,and_iff_right rfl,Option.some.injEq]

def ensure (test : Bool) : Code Env Unit :=
  if test then .done () else .blocked "unexpected counted-loop observation"

theorem ensure_iff {test : Bool} : Trace (ensure test) e () f ↔ test = true ∧ e = f := by
  rw [trace_iff]
  cases test with
  | true => exact ⟨fun run => by cases run; exact ⟨rfl,rfl⟩,fun ⟨_,eq⟩ => by cases eq; exact .done⟩
  | false => exact ⟨fun bad => (by cases bad),fun bad => by cases bad.1⟩

def see (strict : Bool) (k : Key) (v : Objects.Value) : Code Env Unit :=
  .read fun env => ensure (decide (env.read (.script strict) k = some v))

theorem see_iff {v : Objects.Value} : Trace (see strict k v) e () f ↔
    e.read (.script strict) k = some v ∧ e = f := by
  rw [trace_iff,see,Runs.read_iff,← trace_iff,ensure_iff,decide_eq_true_eq]

def declare (strict : Bool) (k : Key) (i : Nat) : Code Env Unit :=
  seq (edit fun env => env.declare (.script strict) k .variable)
    (seq (see strict k .undef) (edit fun env => env.assign (.script strict) k (value i)))

theorem declare_iff : Trace (declare strict k i) e () f ↔
    CountedLoop.Declared e k strict i f := by
  rw [declare,seq_iff]
  constructor
  · rintro ⟨_,created,tail⟩
    obtain ⟨_,read,set⟩ := seq_iff.mp tail
    obtain ⟨initial,rfl⟩ := see_iff.mp read
    exact ⟨_,edit_iff.mp created,initial,edit_iff.mp set⟩
  · rintro ⟨_,created,initial,set⟩
    exact ⟨_,edit_iff.mpr created,seq_iff.mpr ⟨_,see_iff.mpr ⟨initial,rfl⟩,edit_iff.mpr set⟩⟩

def test (strict : Bool) (k : Key) (limit i : Nat) (keep : Bool) : Code Env Unit :=
  seq (see strict k (value i)) (ensure (decide (CountedLoop.compare i limit = keep)))

theorem test_iff {keep : Bool} : Trace (test strict k limit i keep) e () f ↔
    e.read (.script strict) k = some (value i) ∧ CountedLoop.compare i limit = keep ∧ e = f := by
  rw [test,seq_iff]
  constructor
  · rintro ⟨_,read,cmp⟩
    obtain ⟨found,rfl⟩ := see_iff.mp read
    obtain ⟨ok,eq⟩ := ensure_iff.mp cmp
    exact ⟨found,of_decide_eq_true ok,eq⟩
  · rintro ⟨read,cmp,eq⟩
    exact ⟨_,see_iff.mpr ⟨read,rfl⟩,ensure_iff.mpr ⟨decide_eq_true cmp,eq⟩⟩

open Values (Number)

def exactSum (i : Nat) : Bool :=
  match (Number.ofNat i).finiteUnits, (Number.ofNat 1).finiteUnits with
  | some (false,a), some (false,b) =>
    decide ((Number.ofNat (i+1)).finiteUnits = some (false,a+b))
  | _,_ => false

theorem exactSum_iff : exactSum i = true ↔ Increment i := by
  unfold exactSum
  constructor
  · split
    · rename_i a b first one
      exact fun ok => ⟨a,b,first,one,of_decide_eq_true ok⟩
    · intro bad; cases bad
  · rintro ⟨_,_,first,one,eq⟩
    rw [first,one]; exact decide_eq_true eq

def tick (strict : Bool) (k : Key) (i : Nat) : Code Env Unit :=
  seq (ensure (exactSum i)) (edit fun env => env.assign (.script strict) k (value (i+1)))

theorem tick_iff : Trace (tick strict k i) e () f ↔
    Increment i ∧ e.assign (.script strict) k (value (i+1)) = some f := by
  rw [tick,seq_iff]
  constructor
  · rintro ⟨_,inc,set⟩
    obtain ⟨ok,rfl⟩ := ensure_iff.mp inc
    exact ⟨exactSum_iff.mp ok,edit_iff.mp set⟩
  · rintro ⟨inc,set⟩
    exact ⟨_,ensure_iff.mpr ⟨exactSum_iff.mpr inc,rfl⟩,edit_iff.mpr set⟩

end JsProof.Flow.Counter
