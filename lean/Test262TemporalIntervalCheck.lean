import Test262TemporalIntervalRead

/-!
Keep the state of all initialized date bindings. Reject duplicate declarations, access before initialization and reuse of the global result cell before its first write.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInterval
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span Start)
open TemporalDay (Extension same grow Initialized bound Pending)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open TopLevel (Env)
open TemporalMove (Context Store State storedDate Operand)
open TemporalDistance (Call method compute Host Live)
open TemporalLex (Tokens take string)

def names : List Action → List Key
  | [] => []
  | .plain x :: xs => x.name :: names xs
  | .assertion .. :: xs => names xs

def declares : Action → Bool
  | .assertion .declare _ => true
  | _ => false

def separated (xs : List Action) :=
  TemporalDay.unique (scratch :: names xs) && xs.any declares

def acquire (c : Context) (st : Store) : Source → Option DateValue
  | .date start => TemporalMove.make c st start
  | .alias k => storedDate st k

def store (st : Store) : Save → Option Store
  | .inline => some {st with tested := true}
  | .declare => do
    let slot ← TemporalMove.change st.slot .declare
    return {st with slot,tested := true}
  | .update => do
    let slot ← TemporalMove.change st.slot .update
    return {st with slot,tested := true}

def update (c : Context) (st : Store) : Action → Option Store
  | .plain x => do
    let v ← acquire c st x.source
    return st.insert x.name (.date v)
  | .assertion mode call => do
    let _ ← compute c st call
    store st mode

def run (c : Context) (st : Store) : List Action → Option Store
  | [] => some st
  | h::t => do run c (← update c st h) t

def verify (c : Context) (xs : List Action) : Bool :=
  separated xs && match run c {} xs with | some s => s.tested | none => false

def candidate (body : String) : Bool := Id.run do
  let some c := context body | return false
  let some parts := chunks c body | return false
  return verify c (parts.toList.map Prod.snd)

end JsProof.Test262.TemporalInterval
