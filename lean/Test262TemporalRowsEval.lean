import Test262TemporalRowsRead

/-!
The outer store records only Script bindings. Every iteration starts
with a private scope, writes its heap effects and discards that scope
before the next iteration. The success flag requires a real assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRows
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars OptionAt)
open TemporalBoundary (Host Live Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State seek storedDuration Scope)
open TemporalSeries (Row)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

def snapshot (st : Store) : Store := {st with slot := .fresh}

def Loop.ready (st : Store) (x : Entry) (l : Loop) :=
  match l.mode with
  | .each => (storedDuration st x.amount).isSome
  | .codes .. =>
    (seek l.source st.refs).isNone && (seek (key "monthCode") st.refs).isNone &&
    decide (x.row.convert = some (Values.Number.ofNat x.row.month)) &&
    decide (l.source ≠ key "monthCode")

def Loop.good (c : Context) (st : Store) (l : Loop) (x : Entry) :=
  l.ready st x && (TemporalMove.run c (snapshot st) (l.steps x)).isSome

def Loop.check (c : Context) (st : Store) (l : Loop) :=
  (!l.entries.isEmpty && decide (l.entries.length ≤ Arrays.maxLength)) &&
    l.entries.all (l.good c st)

def outer : List Action → List Statement
  | [] => []
  | .plain x :: xs => x :: outer xs
  | .loop _ :: xs => outer xs

def update (c : Context) (st : Store) : Action → Option Store
  | .plain x => TemporalMove.update c st x
  | .loop l => if l.check c st then some {st with tested := true} else none

def run (c : Context) (st : Store) : List Action → Option Store
  | [] => some st
  | h::t => do run c (← update c st h) t

def separated (xs : List Action) := TemporalMove.separated (outer xs)

def verify (c : Context) (xs : List Action) : Bool :=
  separated xs && match run c {} xs with | some s => s.tested | none => false

def candidate (body : String) : Bool := Id.run do
  let some c := TemporalMove.context body | return false
  let some parts := chunks c body | return false
  let xs := parts.toList.map Prod.snd
  return xs.any (fun x => match x with | .loop .. => true | _ => false) && verify c xs

end JsProof.Test262.TemporalRows
