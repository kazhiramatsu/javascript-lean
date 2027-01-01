import FlowTemporalCalendarInputBoth
import FlowCounterCompose

/-!
The reassignment case uses its incoming environment. Push the lexical
TDZ, initialize it, and read the live value back before dispatch. The
second write is an assignment to the initialized binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarInputComposition
open Objects Objects.Temporal TemporalCalendarInput
open TemporalInvalid (Realm Ready text)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalCalendar (Cell Row Sample)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalFuture (calendarIndex literals)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalCalendarInput.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x y : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}
  {a : Intrinsics} {q : Route} {l d : List Literal} {arg : V} {fault : Fault}
open TemporalTextComposition (pick pick_iff)
open TemporalFutureComposition (resolve resolve_iff gate gate_iff Enters getter getter_iff)
open TopLevel (Env)
variable {e b : Env} {scriptBody : Script}


def uninitialized (e : Env) : Env := e.push (key "arg") ⟨none,true⟩

def firstEnv (e : Env) (x : Text) : Env :=
  (uninitialized e).push (key "arg") ⟨some (text x),true⟩

def secondEnv (e : Env) (x y : Text) : Env :=
  (firstEnv e x).push (key "arg") ⟨some (text y),true⟩

def readArg (strict : Bool) : Flow.Counter.Code Env V :=
  .read fun e => match e.read (.script strict) (key "arg") with
    | some v => .done v
    | none => .blocked "calendar argument not initialized"

theorem read_run (h : e.read (.script strict) (key "arg") = some arg) :
    Flow.Counter.Trace (readArg strict) e arg e := by
  rw [readArg,Flow.Counter.trace_iff,Runs.read_iff,h]
  exact .done

def install (strict : Bool) (x : Text) : Flow.Counter.Code Env V :=
  .read fun e =>
    let first := uninitialized e
    .write first <|
      Flow.Counter.seq (Flow.Counter.ensure (first.read (.script strict) (key "arg")).isNone) <|
        Flow.Counter.seq (Flow.Counter.edit fun u => u.initialize (key "arg") (text x)) <|
          readArg strict

def reassign (strict : Bool) (y : Text) : Flow.Counter.Code Env V :=
  Flow.Counter.seq (Flow.Counter.edit fun u => u.assign (.script strict) (key "arg") (text y)) <|
    readArg strict

theorem install_run (strict : Bool) (e : Env) (x : Text) :
    Flow.Counter.Trace (install strict x) e (text x) (firstEnv e x) := by
  rw [install,Flow.Counter.trace_iff,Runs.read_iff,Runs.write_iff,← Flow.Counter.trace_iff]
  have absent : (uninitialized e).read (.script strict) (key "arg") = none :=
    TopLevel.read_head _ _ _ _
  exact Flow.Counter.seq_iff.mpr ⟨_,Flow.Counter.ensure_iff.mpr
    ⟨Option.isNone_iff_eq_none.mpr absent,rfl⟩,Flow.Counter.seq_iff.mpr
      ⟨firstEnv e x,Flow.Counter.edit_iff.mpr (TopLevel.initialize_head _ _ _ _),
        read_run (TopLevel.read_head _ _ _ _)⟩⟩

theorem reassign_run (strict : Bool) (e : Env) (x y : Text) :
    Flow.Counter.Trace (reassign strict y) (firstEnv e x) (text y) (secondEnv e x y) :=
  Flow.Counter.seq_iff.mpr ⟨secondEnv e x y,Flow.Counter.edit_iff.mpr
    (TopLevel.assign_head _ _ _ _ _),read_run (TopLevel.read_head _ _ _ _)⟩

theorem unchanged_other (e : Env) (x y : Text) (strict : Bool) {k : Key}
    (ne : key "arg" ≠ k) :
    (secondEnv e x y).target = e.target ∧
    (secondEnv e x y).read (.script strict) k = e.read (.script strict) k := by
  exact ⟨rfl,by simp only [secondEnv,firstEnv,uninitialized,TopLevel.read_other _ _ ne]⟩

end JsProof.Test262.TemporalCalendarInputComposition
