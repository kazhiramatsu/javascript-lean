import JModelAsyncMachine
import Test262NumeralEval

/-!
A missing binding throws before the right operand is evaluated. A direct
strict eval can reject a legacy numeral before *either* statement runs.
Both boundaries permit an arbitrary effectful continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.NumeralRuntime
open Test262 Numeral Flow.Linear
open AsyncMachine (Ends)
variable {s t : Runtime.State} {name : String} {w : Direct.Writes}
  {out : Runtime.Outcome} {src : String}

def readThen (name : String) (next : Runtime.Datum → Code Runtime.State Runtime.Outcome) :
    Code Runtime.State Runtime.Outcome :=
  .read fun state =>
    match Runtime.get state name with
    | .error e => .done (Runtime.abrupt state e)
    | .ok value => next value

theorem unbound (absent : Runtime.resolve s name = .unresolvable)
    (next : Runtime.Datum → Code Runtime.State Runtime.Outcome) :
    Ends (readThen name next) s out t ↔ out = Runtime.abrupt s .reference ∧ t = s := by
  rw [readThen,AsyncMachine.relation,Flow.Runs.read_iff,Runtime.get,absent]
  constructor
  · intro h
    have done : Flow.Runs machine (.done (Runtime.abrupt s .reference)) s out t := h
    exact ⟨(Flow.Runs.done_iff.mp done).1.symm,(Flow.Runs.done_iff.mp done).2.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact .done

def enter (direct strict : Bool) (w : Direct.Writes)
    (next : Direct.Writes → Code Runtime.State Runtime.Outcome) : Code Runtime.State Runtime.Outcome :=
  fetch (value (direct && strict) w.first.raw) fun _ =>
  fetch (value false w.last.raw) fun _ =>
  fetch (shape w.last.raw) fun tag =>
    if (direct && strict) && tag.legacy then
      .read fun state => .done (Runtime.abrupt state .syntaxError)
    else next w

theorem early (ok : Direct.LegacyLast w) (next : Direct.Writes → Code Runtime.State Runtime.Outcome) :
    Ends (enter true true w next) s out t ↔ out = Runtime.abrupt s .syntaxError ∧ t = s := by
  obtain ⟨⟨_,first⟩,⟨_,last⟩,tag,spelling,old⟩ := ok
  rw [enter,Bool.true_and,value_iff.mpr first,value_iff.mpr last,spelling]
  change Ends (if (true && tag.legacy) then _ else _) s out t ↔ _
  rw [old]
  constructor
  · intro h
    have done : Flow.Runs machine (.done (Runtime.abrupt s .syntaxError)) s out t :=
      Flow.Runs.read_iff.mp (AsyncMachine.relation.mp h)
    exact ⟨(Flow.Runs.done_iff.mp done).1.symm,(Flow.Runs.done_iff.mp done).2.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact Flow.VM.execution_iff.mpr (.read .done)

theorem proceed {direct strict : Bool} (mode : (direct && strict) = false)
    (ok : Direct.LegacyLast w) (next : Direct.Writes → Code Runtime.State Runtime.Outcome) :
    Ends (enter direct strict w next) s out t ↔ Ends (next w) s out t := by
  obtain ⟨⟨_,first⟩,⟨_,last⟩,tag,spelling,_⟩ := ok
  rw [enter,mode,value_iff.mpr (strict_implies_sloppy first),value_iff.mpr last,spelling]
  rfl

def Eval (src : String) :=
  ∃ ts w, LexedWith lexAll true src ts ∧ Direct.parse ts = some w ∧ Direct.LegacyLast w ∧
    ∀ s next, Ends (enter true true w next) s (Runtime.abrupt s .syntaxError) s

theorem direct_file : Direct.Pass src ↔ Eval src := by
  constructor
  · rintro ⟨ts,q,read,parsed,ok,_⟩
    exact ⟨ts,q,read,parsed,ok,fun _ next => (early ok next).mpr ⟨rfl,rfl⟩⟩
  · rintro ⟨ts,q,read,parsed,ok,_⟩
    exact ⟨ts,q,read,parsed,ok,Direct.before_writes ok⟩

end JsProof.JSCert.Registered.NumeralRuntime
