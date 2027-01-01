import FlowTemporalMonthUnpack

/-!
A var head assigns global properties. In the computed-key script the
iteration-local year begins uninitialized and is then initialized. On
leaving either row the VM restores prior lexical frames only.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalMonth
open GeneratorMeta (V key str ascii)
open ArrayCallback (indexValue)
open TopLevel (Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : TemporalMonth.Realm} {p : TemporalMonth.Program}
  {strict era : Bool} {sys : Machine S} {row : Row} {i j k n m y a b tab : Nat}
  {ref : Option ObjectId} {e f d : Env} {o : Object} {x v : V}
variable {call : Calls S} {global : Object}
open Assign (indexKey)
variable {right left : V}
variable {tables : Tables}
open Iteration (Indexed.Cursor)
open Objects.Iteration Objects.Assignment


open Flow.Counter (edit edit_iff see see_iff)

def lexical (strict : Bool) (x : V) : Flow.Counter.Code Env Unit :=
  .read fun env =>
    let pending := env.push year TopLevel.Kind.mutable.initial
    .write pending <|
      Flow.Counter.seq (Flow.Counter.ensure (pending.read (.script strict) year).isNone)
        (edit fun active => active.initialize year x)

theorem lexical_run (tdz :
    (e.push year TopLevel.Kind.mutable.initial).read (.script strict) year = none)
    (init : (e.push year TopLevel.Kind.mutable.initial).initialize year x = some f) :
    Flow.Counter.Trace (lexical strict x) e () f := by
  rw [lexical,Flow.Counter.trace_iff,Flow.Runs.read_iff,Flow.Runs.write_iff,← Flow.Counter.trace_iff]
  exact Flow.Counter.seq_iff.mpr ⟨_,Flow.Counter.ensure_iff.mpr
    ⟨Option.isNone_iff_eq_none.mpr tdz,rfl⟩,edit_iff.mpr init⟩

def assign (strict : Bool) (k : Key) (x : V) : Flow.Counter.Code Env Unit :=
  edit fun env => env.assign (.script strict) k x

def enterHead (strict : Bool) (p : TemporalMonth.Program) (ref : Option ObjectId) (x : V) :
    Flow.Counter.Code Env Unit :=
  match p.source,ref with
  | .entries,some i =>
    Flow.Counter.seq (assign strict year x) <|
      Flow.Counter.seq (assign strict days (.object i)) (see strict days (.object i))
  | .computed,some _ => lexical strict x
  | .condition ..,none => assign strict year x
  | _,_ => .blocked "incorrect month binding form"

theorem head_run (run : Head strict p row e f ref) :
    Flow.Counter.Trace (enterHead strict p ref (yearAtom p row.year).value) e () f := by
  unfold enterHead yearAtom
  cases run with
  | entries src setYear setDays read =>
    rw [src]
    exact Flow.Counter.seq_iff.mpr ⟨_,edit_iff.mpr setYear,Flow.Counter.seq_iff.mpr
      ⟨_,edit_iff.mpr setDays,see_iff.mpr ⟨read,rfl⟩⟩⟩
  | numeric src tdz init _ =>
    rw [src]
    exact lexical_run tdz init
  | simple src changeYear =>
    rw [src]
    exact edit_iff.mpr changeYear

def activate (strict : Bool) (p : TemporalMonth.Program) (ref : Option ObjectId) (x : V) :
    Flow.Counter.Code Env Unit :=
  Flow.Counter.seq (enterHead strict p ref x) (see strict year x)

theorem active_run (entered : Active strict p row ref e f) :
    Flow.Counter.Trace (activate strict p ref (yearAtom p row.year).value) e () f :=
  Flow.Counter.seq_iff.mpr ⟨f,head_run entered.1,see_iff.mpr ⟨entered.2.1,rfl⟩⟩

def pop (e : Env) : Flow.Counter.Code Env Unit := edit fun after => some (leave e after)

theorem pop_run (e f : Env) : Flow.Counter.Trace (pop e) f () (leave e f) := edit_iff.mpr rfl

end JsProof.Test262.TemporalMonthComposition
