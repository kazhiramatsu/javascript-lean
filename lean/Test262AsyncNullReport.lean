import Test262AsyncNullAccess

/-!
Only normal closure reaches the two assertions. The asyncTest helper
calls $DONE with no argument on fulfillment and with the rejection
reason on failure. All admitted errors are truthy object values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncNull
open Async (Outcome unitResult)
open AsyncClose (Memory Exit)

inductive Counter where
  | iterations
  | gets
  deriving DecidableEq

structure Check where
  counter : Counter
  actual : Nat
  expected : Nat
  deriving DecidableEq

def Check.holds (c : Check) : Bool :=
  (AsyncEdge.value (some c.actual)).same (AsyncEdge.value (some c.expected))

structure Report where
  checks : List Check
  result : Outcome

def failed := Outcome.rejected (.testError 13)

def compare (p : Program) (m : Memory) : Report :=
  let a : Check := ⟨.iterations,m.iterations,p.expectedIterations⟩
  let b : Check := ⟨.gets,m.writes,p.expectedGets⟩
  if a.holds then
    ⟨[a,b],if b.holds then unitResult else failed⟩
  else ⟨[a],failed⟩

def observe (p : Program) (m : Memory) : Exit → Option Report
  | .normal () => some (compare p m)
  | exit => do return ⟨[],← AsyncClose.Exit.result exit⟩

def report (p : Program) : Report :=
  match p.getter with
  | .null | .undef => compare p (closed p {}).extra
  | .flag => ⟨[],.rejected (.object 10)⟩
  | .raises => ⟨[],.rejected (.testError 9)⟩

def forward : Outcome → Async.Value
  | .fulfilled _ => Async.undef
  | .rejected e => e

theorem observation (p : Program) :
    observe p (closed p {}).extra p.getter.exit = some (report p) := by
  cases p with
  | mk n g i j => cases g <;> rfl

theorem check_one (k : Counter) {n : Nat} (safe : AsyncEdge.Safe (some n)) :
    (Check.mk k 1 n).holds = true ↔ n = 1 := by
  have one : AsyncEdge.Safe (some 1) := by decide
  rw [Check.holds,AsyncEdge.same_iff one safe]
  exact ⟨fun h => (Option.some.inj h).symm,fun h => congrArg some h.symm⟩

def successful (p : Program) : Prop :=
  p.expectedIterations = 1 ∧ p.expectedGets = 1 ∧
  report p = ⟨[⟨.iterations,1,1⟩,⟨.gets,1,1⟩],unitResult⟩

theorem compared {p : Program} (safe : p.SafeInput)
    (h : forward (compare p (closed p {}).extra).result = Async.undef) :
    p.expectedIterations = 1 ∧ p.expectedGets = 1 := by
  let a : Check := ⟨.iterations,1,p.expectedIterations⟩
  let b : Check := ⟨.gets,1,p.expectedGets⟩
  change forward (if a.holds then
    Report.mk [a,b] (if b.holds then unitResult else failed)
    else Report.mk [a] failed).result = Async.undef at h
  cases chk : a.holds with
  | false => rw [chk] at h; cases h
  | true =>
    cases chk' : b.holds with
    | false => rw [chk,chk'] at h; cases h
    | true => exact ⟨(check_one _ safe.2.1).mp chk,(check_one _ safe.2.2).mp chk'⟩

theorem comparison {p : Program} (safe : p.SafeInput)
    (h : forward (report p).result = Async.undef) :
    (p.getter = .null ∨ p.getter = .undef) ∧ successful p := by
  have mode : (p.getter = .null ∨ p.getter = .undef) ∧
      report p = compare p (closed p {}).extra := by
    unfold report at h ⊢
    cases kind : p.getter with
    | null => exact ⟨.inl rfl,rfl⟩
    | undef => exact ⟨.inr rfl,rfl⟩
    | flag | raises => rw [kind] at h; cases h
  rw [mode.2] at h
  obtain ⟨a,b⟩ := compared safe h
  refine ⟨mode.1,a,b,?_⟩
  rw [mode.2,compare,a,b]
  let x : Check := ⟨.iterations,1,1⟩
  let y : Check := ⟨.gets,1,1⟩
  change (if x.holds then Report.mk [x,y] (if y.holds then unitResult else failed)
          else Report.mk [x] failed) = Report.mk [x,y] unitResult
  have one : AsyncEdge.Safe (some 1) := by decide
  have first : x.holds = true := (check_one .iterations one).mpr rfl
  have second : y.holds = true := (check_one .gets one).mpr rfl
  rw [first,second]
  rfl

theorem non_callable {p : Program} (h : p.getter = .flag) :
    report p = ⟨[],.rejected (.object 10)⟩ := by rw [report,h]

theorem abrupt {p : Program} (h : p.getter = .raises) :
    report p = ⟨[],.rejected (.testError 9)⟩ := by rw [report,h]

end JsProof.Test262.AsyncNull
