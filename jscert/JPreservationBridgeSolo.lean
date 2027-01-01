import JPreservationBridgeFile
import JPreservationCanonicalBranch
import JPreservationLabelExample

/-!
No preceding expression. Empty normal completions become undefined
at the eval result boundary. The label grammar is the specific name
accepted by Flow.read. For the empty statement, translate_syntax.ml
maps Skip to Coq_stat_block [] (interp/src, line 181).
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)


def labelName := "test262id"
def labelKey := units [116,101,115,116,50,54,50,105,100]

theorem name_text : labelKey = text labelName := by rfl

theorem name_ok : Name labelKey :=
  ⟨[116,101,115,116,50,54,50,105,100],rfl,by simp [Values.Text.Valid],by decide⟩

def stopLabel := T.node "stat_break" [Labeled.named labelKey]
def stopHere := Statement.jump (.stop (some labelName))

inductive Solo where
  | single (p : Construct)
  | emptyIf (x : Constant)
  | labeled (x : Constant)
  | leave (before after : Arm)

def Solo.source : Solo → List Lexeme
  | .single p => p.tokens
  | .emptyIf x => [.word "if",.lp,x.token,.rp,.semi]
  | .labeled x => [.word labelName,.colon,x.token,.semi]
  | .leave a b => [.word labelName,.colon,.lc] ++ words a ++
      [.word "break",.word labelName,.semi] ++ words b ++ [.rc]

def Solo.statement : Solo → Statement
  | .single p => p.statement
  | .emptyIf x => .choose (.literal x.value) .blank .blank
  | .labeled x => .label labelName (.value x.value)
  | .leave a b => .label labelName (.block ((values a ++ [stopHere]) ++ values b))

def Solo.flow (q : Solo) : Completions.Flow.Script := ⟨[],.none,.block [q.statement]⟩

def Solo.ast (labs : T) : Solo → T
  | .single p => p.ast labs
  | .emptyIf x => Branch.branch (Series.expr x.term) (block []) absent
  | .labeled x => Labeled.wrap labelKey (Series.evaluate x.term)
  | .leave a b => Labeled.wrap labelKey (Sequence.block ((terms a ++ [stopLabel]) ++ terms b))

def Solo.raw (q : Solo) := q.ast nilV
def Solo.code (q : Solo) := q.ast Loop.plain

def Solo.program (q : Solo) (strict : Bool) := Series.top strict [q.raw]

def Solo.old : Solo → Option Scalar
  | .single p => p.payload
  | .emptyIf _ => none
  | .labeled x => some x.value
  | .leave a _ => output a

def Solo.current : Solo → Option Scalar
  | .single p => some p.modern
  | .emptyIf _ => some .undef
  | .labeled x => some x.value
  | .leave a _ => output a

def Solo.store (s : T) (n : Nat) : Solo → T
  | .single p => p.store s n
  | _ => s

def Solo.events : Solo → List Completions.Event
  | .single p => p.events
  | .emptyIf x => [.choose x.value.test]
  | .labeled _ | .leave _ _ => []

def Solo.after (q : Solo) (s : Completions.State) := {s with log := s.log ++ q.events}

theorem Solo.same (q : Solo) : q.old.getD .undef = q.current.getD .undef := by
  cases q <;> rfl

theorem Solo.observed (q : Solo) :
    observe (result "normal" (slot q.old)) = scalar (q.current.getD .undef) := by
  rw [← q.same]
  cases q.old <;> rfl

theorem Solo.slot_iff (q : Solo) :
    result "normal" (slot q.old) = encode ⟨.normal,q.current⟩ ↔
      q.old.isSome = q.current.isSome := by
  cases q with
  | labeled | leave => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | emptyIf => constructor <;> intro bad <;> cases bad
  | single p =>
    change result "normal" (slot p.payload) = encode ⟨.normal,some (p.payload.getD .undef)⟩ ↔
      p.payload.isSome = true
    cases p.payload with
    | none => constructor <;> intro bad <;> cases bad
    | some _ => exact ⟨fun _ => rfl,fun _ => rfl⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison
