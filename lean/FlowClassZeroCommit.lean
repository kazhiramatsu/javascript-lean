import FlowClassZeroEngine

/-! The append is committed before the empty-match advance. Exceptions keep the conversion or rejected-set heap. A nonempty match skips both. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpZero.ZeroFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpClosures (localVar write Reply unsupported)
open RegExpCursor.CursorFlow (protect protect_effect locked_iff)
open RegExpMatch.AccessFlow (path_effect resolves assign assign_effect assigned)
open RegExpIterator (functionPrototype)
open RegExpExec (zeroKey lastKey execKey)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringMatchIterator (builtinExec)
variable {h t : World} {s : Text} {c : Context} {p : Program}
  {i : ObjectId} {e : Effect} {v : V}

variable {n j array : Nat} {q : RegExpExec.Request} {u w z : World}

def commit (c : Context) (q : RegExpExec.Request) (array n j : Nat) (s : Text) :=
  Flow.MatchSchedule.commit (engine c) fire (ops c).exec q array n j s

theorem commit_iff {out} :
    Runs machine (commit c q array n j s) h out t ↔
      Objects.RegExpMatches.commit (ops c).exec q array n j s h = some (out,t) :=
  Flow.MatchSchedule.commit_iff (ops := (ops c).exec) (engine_models c) fires q array n j s

theorem conversion_failed {err}
    (added : Objects.RegExpMatches.Appended h array n [] t)
    (get : RegExpExec.Read (ops c).exec t q.receiver lastKey (.normal v,u))
    (bad : Strings.Coerced (ops c).exec.strings u v .number (ops c).exec.strings.codec.asNumber
      (.throwValue err,z)) :
    Runs machine (commit c q array n j []) h (.throwValue err) z :=
  commit_iff.mpr (late_error added get bad)

theorem write_failed {x}
    (added : Objects.RegExpMatches.Appended h array n [] t)
    (get : RegExpExec.Read (ops c).exec t q.receiver lastKey (.normal v,u))
    (number : Strings.Coerced (ops c).exec.strings u v .number (ops c).exec.strings.codec.asNumber
      (.normal x,w))
    (refused : Objects.Set (ops c).exec.setter w q.receiver lastKey
       (.primitive (.number (RegExpExec.index q.subject q.unicode x))) (.object q.receiver)
       (ops c).exec.fuel (.normal false,z)) :
    Runs machine (commit c q array n j []) h .typeError z :=
  commit_iff.mpr (late_write added get number refused)

theorem nonempty (ne : s ≠ []) (added : Objects.RegExpMatches.Appended h array n s t) :
    Runs machine (commit c q array n j s) h (.normal (some j)) t :=
  commit_iff.mpr (skipped ne added)

end JsProof.Test262.RegExpZero.ZeroFlow
