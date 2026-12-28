import ObjectRegExpMatchAppend
import ObjectRegExpUnitDispatch

/-! ECMA-262 (2025) §22.2.6.8 step 6.e. Run exec, observe result[0]
and perform ToString before defining a fresh data property. Only the
empty string causes the subsequent ToLength and strict cursor write.
The relation retains each intermediate heap on all abrupt paths. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpMatches
open Values (Text)
open RegExpExec (Ops Request zeroKey Advanced advanceIfEmpty)
open Outcome (after Follows)

variable {S : Type} {ops : Ops S} {q : Request} {h : Heap S}
  {i array : ObjectId} {s : Text}

abbrev Answer (S : Type) := Outcome S (Option ObjectId)

def commit (ops : Ops S) (q : Request) (array n i : Nat) (s : Text) (h : Heap S) :=
  (append h array n s).bind (advanceIfEmpty ops q i s)

def Committed (ops : Ops S) (q : Request) (array n i : Nat) (s : Text) (h : Heap S)
    (out : Answer S) :=
  ∃ t, Appended h array n s t ∧ Advanced ops q i s t out

theorem commit_iff :
    commit ops q array n i s h = some out ↔ Committed ops q array n i s h out := by
  constructor
  · intro ok
    obtain ⟨t,hit,advance⟩ := Assign.bind_some_iff.mp ok
    exact ⟨t,append_iff.mp hit,RegExpExec.advance_iff.mp advance⟩
  · rintro ⟨t,hit,advance⟩
    rw [commit,append_iff.mpr hit]
    exact RegExpExec.advance_iff.mpr advance

theorem nonempty (text : s ≠ []) (pushed : Appended h array n s t) :
    commit ops q array n i s h = some (.normal (some i),t) :=
  commit_iff.mpr ⟨t,pushed,.nonempty text⟩

theorem empty (pushed : Appended h array n [] t)
    (bumped : RegExpExec.Bumped ops q.subject q.unicode q.receiver i t out) :
    commit ops q array n i [] h = some out :=
  commit_iff.mpr ⟨t,pushed,.empty rfl bumped⟩

def inspect (ops : Ops S) (q : Request) (array n : Nat) :
    Option ObjectId → Heap S → Option (Answer S)
  | none,h => some (.normal none,h)
  | some i,h =>
    after (RegExpExec.get ops h i zeroKey) fun v t =>
      after (Strings.toText ops.strings t v) (commit ops q array n i)

def Inspected (ops : Ops S) (q : Request) (array n : Nat) :
    Option ObjectId → Heap S → Answer S → Prop
  | none,h,out => (Completion.normal none,h) = out
  | some i,h,out =>
    Follows (RegExpExec.Read ops h i zeroKey) (fun v t =>
      Follows (Strings.Coerced ops.strings t v .string ops.strings.codec.asText)
        (Committed ops q array n i)) out

theorem inspect_iff :
    inspect ops q array n result h = some out ↔ Inspected ops q array n result h out := by
  cases result with
  | none => exact ⟨Option.some.inj,congrArg some⟩
  | some =>
    exact Outcome.after_iff (fun _ => RegExpExec.read_iff) fun _ _ =>
      Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => commit_iff

def next (ops : Ops S) (q : Request) (array n : Nat) (h : Heap S) :=
  after (RegExpExec.run ops h q.receiver q.subject) (inspect ops q array n)

def Next (ops : Ops S) (q : Request) (array n : Nat) (h : Heap S) :=
  Follows (RegExpExec.Executes ops h q.receiver q.subject) (Inspected ops q array n)

theorem next_iff : next ops q array n h = some out ↔ Next ops q array n h out :=
  Outcome.after_iff (fun _ => RegExpExec.run_iff) fun _ _ => inspect_iff

end JsProof.Objects.RegExpMatches
