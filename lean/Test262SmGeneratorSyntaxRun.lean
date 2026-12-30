import Test262SmGeneratorSyntaxRead
import Test262GeneratorPause
import ObjectIteratorResult

/-!
The bare yield case creates and reads a fresh iterator result. If its operand starts on the original line, that value differs from undefined. Each dynamic syntax failure allocates and catches a fresh SyntaxError in the same realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorSyntax
open Values (Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish numberToken textToken)
open GeneratorMeta (unpack repack)
open Objects
open GeneratorMeta (V num)
open TryCatch (World)

def make (h : World) (v : V) (done : Bool) := IteratorResult.create h 0 v done
def host (h : World) (v : V) : Option (V × World) :=
  some (.object (make h v false).1,(make h v false).2)

def old (line : Bool) (n : Nat) : V := if line then .undef else num n

def start (line : Bool) (n : Nat) (h : World) : GeneratorPause.State V World :=
  ⟨.start (.perform (old line n) GeneratorControl.Flow.yieldValue),h⟩

def First (line : Bool) (n : Nat) (h t : World) :=
  ∃ i k, GeneratorPause.Observed host make (start line n h) .undef
    (.normal i,⟨.paused k,t⟩) ∧
    IteratorResult.Created h 0 .undef false i t ∧
    Get TryCatch.calls t i IteratorResult.valueKey (.object i) 1 (.normal .undef,t) ∧
    Get TryCatch.calls t i IteratorResult.doneKey (.object i) 1 (.normal (.primitive (.flag false)),t)

theorem first_exact (line n h) :
    GeneratorPause.Observed host make (start line n h) .undef
      (.normal (make h (old line n) false).1,
        ⟨.paused (fun q => .stop (GeneratorControl.injected q)),(make h (old line n) false).2⟩) :=
  GeneratorPause.observed_iff.mp rfl

theorem first (n : Nat) (h : World) : First true n h (make h .undef false).2 :=
  let allocated := IteratorResult.created h 0 .undef false
  ⟨_,_,first_exact true n h,allocated,allocated.reads _⟩

theorem First.break {line n h t} (ok : First line n h t) : line = true := by
  obtain ⟨i,k,seen,node,_⟩ := ok
  have creation := IteratorResult.created h 0 (old line n) false
  obtain ⟨a,b⟩ := Prod.mk.inj (seen.unique (first_exact line n h))
  cases a;cases b
  cases line with
  | true => rfl
  | false => cases node.2.1.symm.trans creation.2.1

def Invalid (mode : Mode) (s : Text) :=
  Malformed mode s ∧ match mode with
    | .constructor => True
    | .indirect => SmCaught.Rejected (invalid .indirect) s

theorem invalid_decided {mode s} : invalid mode s = true ↔ Invalid mode s := by
  constructor
  · intro yes
    refine ⟨invalid_iff.mp yes,?_⟩
    cases mode with
    | constructor => trivial
    | indirect => exact SmCaught.rejected_iff.mp yes
  · exact fun yes => invalid_iff.mpr yes.1

inductive Step : Event → World → World → Prop where
  | define : diagnose pos form = none → Step (.define pos form) h h
  | objectKey : Step (.objectKey n) h h
  | probe : Invalid mode s → SmCaught.Checked h t → Step (.probe mode s) h t
  | next : First line n h t → Step (.next line n) h t

def valid : Event → Bool
  | .define pos f => (diagnose pos f).isNone
  | .objectKey _ => true
  | .probe mode s => invalid mode s
  | .next line _ => line

theorem step_iff {h} (ready : SmCaught.Ready h) (e : Event) :
    valid e = true ↔ ∃ t, Step e h t ∧ SmCaught.Ready t := by
  constructor
  · intro ok
    cases e with
    | define pos form =>
      cases val : diagnose pos form with
      | none => exact ⟨h,.define val,ready⟩
      | some bad => rw [valid,val] at ok;cases ok
    | objectKey n => exact ⟨h,.objectKey,ready⟩
    | probe mode s => exact ⟨_,.probe (invalid_decided.mp ok) ready.caught,ready.after⟩
    | next line n =>
      change line = true at ok
      cases ok
      exact ⟨_,.next (first n h),Heap.allocate_preserves ready _⟩
  · rintro ⟨_,seen,_⟩
    cases seen with
    | define d => rw [valid,d];rfl
    | objectKey => rfl
    | probe bad _ => exact invalid_decided.mpr bad
    | next first => exact first.break

inductive Steps : Program → World → World → Prop where
  | done : Steps [] h h
  | step : Step e h t → SmCaught.Ready t → Steps es t u → Steps (e::es) h u

theorem steps_iff {h} (ready : SmCaught.Ready h) (p : Program) :
    p.all valid = true ↔ ∃ t, Steps p h t := by
  induction p generalizing h with
  | nil =>
    exact ⟨fun _ => ⟨_,.done⟩,fun _ => rfl⟩
  | cons e es ih =>
    rw [List.all_cons,Bool.and_eq_true,step_iff ready]
    constructor
    · rintro ⟨⟨t,run,ok⟩,rest⟩
      obtain ⟨_,more⟩ := (ih ok).mp rest
      exact ⟨_,.step run ok more⟩
    · rintro ⟨_,seen⟩
      cases seen with
      | step run ok rest => exact ⟨⟨_,run,ok⟩,(ih ok).mpr ⟨_,rest⟩⟩

end JsProof.Test262.SmGeneratorSyntax
