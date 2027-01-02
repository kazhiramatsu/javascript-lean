import FlowEvalResultControl
import Test262EvalResultInner

/-!
The body compiler returns the original empty, normal or thrown
completion. Only the admitted increment at the value one is supported.
The caller observes writes through the same state projection. Strict
eval var uses independent storage even when x exists in the caller.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalResultComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str)
open EvalResult (Slot State Control Site)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {strings caller strict del : Bool} {x : Slot}
  {v w : V} {c : EvalResult.Completion}


open EvalResult (engine)
def write (x : Slot) (v : V) : Code State EvalResult.Completion :=
  (assign x v).bind fun _ => .done (.normal v)

theorem write_eq (x : Slot) (v : V) (s : State) :
    effect (write x v) s = EvalResult.write s x v := by
  rw [write,resume,assign_eq,EvalResult.write]
  cases s.assign x v <;> rfl

def variableStatement (strict : Bool) (n : Nat) : Code State EvalResult.Completion :=
  if strict then (isolate {} (initializeVar n false)).bind fun _ => .done .empty
  else (initializeVar n true).bind fun _ => .done .empty

theorem variable_eq (direct strict : Bool) (n : Nat) (s : State) :
    effect (variableStatement strict n) s = EvalResult.evaluate direct strict (.declare n) s := by
  cases strict with
  | true =>
    rw [variableStatement,ite_eq_left rfl,sequence,isolate_eq,store_effect,init_eq]
    rfl
  | false =>
    rw [variableStatement,ite_eq_right (by decide),resume,init_eq,EvalResult.evaluate]
    cases s.declare .varX true with
    | none => rfl
    | some t =>
      change (t.assign .varX (num n) >>= fun u => some (EvalResult.Completion.empty,u)) = _
      rfl

def body (_direct strict : Bool) : EvalResult.Code → Code State EvalResult.Completion
  | .flow k => flow k
  | .declare n => variableStatement strict n
  | .lookup x => (read x).bind fun v => .done (.normal v)
  | .store x n => write x (num n)
  | .copy x y => (read y).bind (write x)
  | .increment x => (read x).bind fun v =>
    Flow.Linear.require (v = num 1) (write x (num 2))
  | .literal n => .done (.normal (num n))
  | .quoted text => .done (.normal (.primitive (.text text)))
  | .raise n => .done (.thrown (num n))

theorem modeled : EvalTransfer.Models engine body := by
  intro direct strict stmt s
  change effect _ _ = EvalResult.evaluate direct strict stmt s
  cases stmt with
  | flow k => exact flow_eq ..
  | declare n => exact variable_eq ..
  | lookup x =>
    rw [body,sequence,read_eq,EvalResult.evaluate]
    cases s.read x <;> rfl
  | store x n => exact write_eq ..
  | copy x y =>
    rw [body,sequence,read_eq,EvalResult.evaluate]
    cases s.read y with
    | none => rfl
    | some v => exact write_eq ..
  | increment x =>
    rw [body,sequence,read_eq,EvalResult.evaluate]
    cases s.read x with
    | none => rfl
    | some v =>
      dsimp only [Option.map,Option.bind,Bind.bind]
      rw [require_eq,write_eq];rfl
  | literal | quoted | raise => rfl

def invoke := EvalTransfer.perform engine body

theorem invoke_eq (strings : Bool) (site : Site) (v : V) (s : State) :
    effect (invoke strings site v) s = EvalResult.perform engine strings site v s :=
  EvalTransfer.perform_eq modeled ..

theorem invoke_iff {site : Site} :
    Trace (invoke strings site v) s c t ↔ EvalResult.Performs engine strings site v s c t :=
  EvalTransfer.perform_iff modeled

theorem privateVar (direct : Bool) (n : Nat) (s : State) :
    Trace (body direct true (.declare n)) s .empty s :=
  trace_iff.mpr ((modeled ..).trans (EvalResult.privateVar direct n s))

theorem freshVar (direct : Bool) (n : Nat) :
    ∃ s, Trace (body direct false (.declare n)) {} .empty s ∧
      s.global.own Slot.varX.key = some (.data (num n) true true true) := by
  obtain ⟨_,run,yes⟩ := EvalResult.freshVar direct n
  exact ⟨_,trace_iff.mpr ((modeled ..).trans run),yes⟩

theorem incremented {e d : Bool} (site : Site)
    (had : s.global.own x.key = some (.data (num 1) true e d)) :
    ∃ t, Trace (body site.direct (site.strict false) (.increment x)) s (.normal (num 2)) t ∧
      t.global.own x.key = some (.data (num 2) true e d) ∧ t.objects = s.objects := by
  obtain ⟨_,run,rest⟩ := EvalResult.incremented site had
  exact ⟨_,trace_iff.mpr ((modeled ..).trans run),rest⟩

end JsProof.Test262.EvalResultComposition
