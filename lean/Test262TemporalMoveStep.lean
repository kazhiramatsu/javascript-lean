import Test262TemporalMoveEffect

/-!
A single accepted transition extends the heap and preserves every
earlier binding. The next environment has exactly the declarations
of the remaining statements still pending.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMove
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Expected Calendars At OptionAt)
open TemporalBoundary (Host Live Start Span)
open TemporalDay (Extension same grow)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)

open TopLevel (Env Goal)
open TemporalDay (bound Pending Initialized)
variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u : World S}
  {a b h : Calendars} {x : Start} {d : Amount} {i j : ObjectId} {v z : DateValue}
  {k : Key} {g : Goal} {arg : V} {item : Item}
open Shift (unpack requireTrue)
variable {strict : Bool} {xs : List Statement} {next : Store} {head : Statement}

theorem progress (strict : Bool) (s : State r c st e w a) (sc : Scope st e (head::xs))
    (ok : update c st head = some next) : Progress strict r c e w a head xs next := by
  cases head with
  | calendar =>
    cases ok
    exact calendarStep strict s sc
  | options =>
    cases ok
    exact optionsStep strict s sc
  | duration k d =>
    rw [update] at ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    cases ok
    exact durationStep strict s sc (requireTrue valid)
  | date k x =>
    rw [update] at ok
    obtain ⟨v,built,ok⟩ := unpack ok
    cases ok
    exact dateStep strict s sc built
  | inspect src exp =>
    rw [update] at ok
    obtain ⟨v,built,ok⟩ := unpack ok
    obtain ⟨_,eq,ok⟩ := unpack ok
    cases ok
    obtain ⟨i,t,b,checked,valid,slot,ex⟩ := receiver (op := src) strict s built
    have view := TemporalBoundary.observed (e := exp) (p := c.p) valid (requireTrue eq)
    exact ⟨e,t,b,⟨rfl,i,v,checked,valid,slot,view⟩,ex,sc,(s.extend ex).locals rfl (fun h => h)⟩
  | normal call exp =>
    rw [update] at ok
    obtain ⟨out,ans,ok⟩ := unpack ok
    cases out with
    | rangeError => contradiction
    | normal v =>
      obtain ⟨_,eq,ok⟩ := unpack ok
      cases ok
      obtain ⟨t,b,checked,ex⟩ := invoked strict s ans
      have view := TemporalBoundary.observed (e := exp) checked.valid (requireTrue eq)
      exact ⟨e,t,b,⟨rfl,v,checked,view⟩,ex,sc,(s.extend ex).locals rfl (fun h => h)⟩
  | rejected call =>
    rw [update] at ok
    obtain ⟨out,ans,ok⟩ := unpack ok
    cases out with
    | normal => contradiction
    | rangeError =>
      cases ok
      obtain ⟨t,b,checked,ex⟩ := invoked strict s ans
      exact ⟨e,t,b,⟨rfl,checked.rejected,checked⟩,ex,sc,(s.extend ex).locals rfl (fun h => h)⟩
  | roundTrip m src first second exp =>
    rw [update] at ok
    obtain ⟨y,mode,ok⟩ := unpack ok
    obtain ⟨v,work,ok⟩ := unpack ok
    obtain ⟨_,eq,ok⟩ := unpack ok
    cases ok
    obtain ⟨i,t,b,checked,valid,ex⟩ := chained strict s work
    obtain ⟨f,write,more,post⟩ := assign strict sc (s.extend ex) i mode
    exact ⟨f,t,b,⟨i,v,checked,write,TemporalBoundary.observed valid (requireTrue eq)⟩,ex,more,post⟩

end JsProof.Test262.TemporalMove
