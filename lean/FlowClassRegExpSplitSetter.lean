import FlowClassRegExpSplitExec
import Test262RegExpSplitLast

/-! A setter stores the trial index before reading the optional log.
    The log records the rendered index and the caller's separator. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitDynamic.SplitFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate raise)
open RegExpClosures (write localVar read_back)
open RegExpMatch.AccessFlow (path path_effect resolves)
open Values (Text Datum)

def append (v : V) : Option (String × Text) → Code Unit
  | none => .done ()
  | some (name,tail) => .read fun h => fetch (localVar h name) fun before =>
    match before with
    | .primitive (.text old) =>
      match v with
      | .primitive (.number n) => fetch (NumberText.render n) fun chars =>
        .write (write h name (.primitive (.text (old ++ (chars ++ tail))))) (.done ())
      | _ => .blocked "non-numeric lastIndex"
    | _ => .blocked "non-text log"

theorem append_effect (v log h) :
    effect (append v log) h = (trace h v log).map receipt := by
  cases log with
  | none => rfl
  | some pair =>
    obtain ⟨name,tail⟩ := pair
    rw [append,effect,trace]
    apply Flow.Linear.Gate.found
    intro before
    cases before with
    | primitive d =>
      cases d with
      | text old =>
        cases v with
        | primitive d =>
          cases d with
          | number n =>
            dsimp only
            apply Flow.Linear.Gate.found
            intro chars
            rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl

def writeCursor (v : V) : Setter → OutcomeCode V
  | .raise => raise
  | .store name log => .read fun h => .write (save h v name)
    ((append v log).bind fun _ => .done (.normal .undef))

theorem write_effect (v s h) : effect (writeCursor v s) h = setter h v s := by
  cases s with
  | raise => rfl
  | store name log =>
    rw [writeCursor,effect,effect,sequence,append_effect,setter]
    cases trace (save h v name) v log <;> rfl

theorem write_iff {v s h out t} :
    Runs machine (writeCursor v s) h out t ↔ DidSet h v s (out,t) := by
  rw [Flow.Linear.runs_iff,write_effect]
  refine ⟨did_set,?_⟩
  intro done
  cases done with
  | raise => rfl
  | store hit =>
    cases hit with
    | silent => rfl
    | append found eq render final _ =>
      subst v t
      rw [setter,trace,found]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [render]
      rfl

def readCursor : Getter → OutcomeCode V
  | .raise => raise
  | .read e => leave (.value e)

theorem read_effect (g h) : effect (readCursor g) h = getter h g := by
  cases g with
  | raise => rfl
  | read e => exact leave_effect (.value e) h

end JsProof.Test262.RegExpSplitDynamic.SplitFlow
