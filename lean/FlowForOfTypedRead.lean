import FlowForOfTypedWrite
import Test262ForOfTypedRun

/-!
A projected loop round first reads the current bytes, decodes the
actual element and checks it against the queue head. Only then does a
write run. The complete byte store is passed to the following round.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfTypedComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf (Pull Scalar Exit Final)
open ForOf.Typed (Edit cell datum supported allowed)
open ForOfComposition (Actions Models)
variable {p : Program} {s t : World} {e : Option Edit} {r : Final World}
open ByteConversions (Field)
open ForOfComposition (execute execute_eq)
open Objects.DataViews (Bytes)
open Objects.TypedArrays (Fixed)
open TypedArrayConversion (element signature)
open ForOf.Typed (Writes Initialization Mirrors converted)
variable {a : Fixed} {le : Bool} {i x : Nat} {f : Field} {h k : Bytes} {xs : List Nat}
open ForOf.Typed (Action applyEdit queue ByteRun)
variable {n : Nat} {w v : Scalar}

def edit (a : Fixed) (f : Field) (le : Bool) : Option Edit → Code Bytes Unit
  | none => .done ()
  | some change => write a f le change.index change.value

theorem edited (tr : Trace (edit a f le e) h () k) : Action a f le e h k := by
  cases e with
  | none => exact (done_iff.mp tr).2
  | some => exact written tr

theorem modify (ok : allowed f a.count e = true) (prior : Mirrors a f le xs h) :
    ∃ k, Trace (edit a f le e) h () k ∧ Mirrors a f le (applyEdit e xs) k := by
  cases e with
  | none => exact ⟨h,done_iff.mpr ⟨rfl,rfl⟩,prior⟩
  | some change =>
    rw [allowed,Bool.and_eq_true] at ok
    obtain ⟨k,tr⟩ := enabled prior.kind ok.2 (of_decide_eq_true ok.1) le h
    exact ⟨k,tr,prior.changed (written tr)⟩

def read (a : Fixed) (f : Field) (le : Bool) (i : Nat) : Code Bytes Objects.Value :=
  if i < a.count then
    .read fun h => .done (f.format.decode ((a.span le i).read h))
  else .done .undef

theorem read_eq (a : Fixed) (f : Field) (le : Bool) (i : Nat) (h : Bytes) :
    effect (read a f le i) h = some (a.get f.format le i h,h) := by
  rw [read,Fixed.get]
  by_cases inside : i < a.count
  · rw [ite_eq_left inside,ite_eq_left inside];rfl
  · rw [ite_eq_right inside,ite_eq_right inside];rfl

theorem read_iff {y : Objects.Value} :
    Trace (read a f le i) h y k ↔ a.get f.format le i h = y ∧ h = k := by
  rw [Trace,trace_iff,read_eq,Option.some.injEq,Prod.mk.injEq]

def sample (a : Fixed) (f : Field) (le : Bool) (s : World) : Code Bytes (Nat × Nat × List Nat) :=
  require (s.index < a.count) <|
  (read a f le s.index).bind fun found =>
    fetch (cell s.table s.index) fun value =>
      require (found = .primitive (datum value)) <|
      match s.expected with
      | [] => .blocked "empty counter queue"
      | y::tail =>
        require (datum value = datum y) <|
        require ((queue (y::tail)).shift = queue tail) <|
          .done (value,y,tail)

theorem sample_iff {y : Nat} {tail : List Nat} :
    Trace (sample a f le s) h (x,y,tail) k ↔
      s.index < a.count ∧ a.get f.format le s.index h = .primitive (datum x) ∧
      cell s.table s.index = some x ∧ s.expected = y::tail ∧
      datum x = datum y ∧ (queue s.expected).shift = queue tail ∧ h = k := by
  rw [Trace,Flow.VM.execution_iff,sample,require_iff,Flow.Runs.bind_iff]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨found,mid,first,rest⟩
    obtain ⟨rfl,rfl⟩ := read_iff.mp (Flow.VM.execution_iff.mpr first)
    cases eq : cell s.table s.index with
    | none => rw [eq] at rest;cases rest
    | some v =>
      rw [eq,fetch,require_iff] at rest
      obtain ⟨get,next⟩ := rest
      cases ep : s.expected with
      | nil => rw [ep] at next;cases next
      | cons z zs =>
        rw [ep] at next
        dsimp only at next
        rw [require_iff,require_iff,Flow.Runs.done_iff] at next
        obtain ⟨same,shift,eqs,rfl⟩ := next
        cases eqs
        exact ⟨get,rfl,rfl,same,shift,rfl⟩
  · rintro ⟨get,atIndex,expected,same,shift,rfl⟩
    refine ⟨_,h,Flow.VM.execution_iff.mp (read_iff.mpr ⟨get,rfl⟩),?_⟩
    rw [atIndex,fetch,require_iff,expected]
    dsimp only
    rw [require_iff,require_iff,Flow.Runs.done_iff]
    rw [expected] at shift
    exact ⟨rfl,same,shift,rfl,rfl⟩

end JsProof.Test262.ForOfTypedComposition
