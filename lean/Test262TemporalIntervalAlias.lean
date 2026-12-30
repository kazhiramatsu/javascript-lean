import Test262TemporalIntervalScope

/-!
An alias reads an already initialized lexical cell and preserves the object's identity and its calendar. A new property bag must pass the full conversion and allocation proof.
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
open TemporalChain (Global Write)
variable {S : Type} {r : Host} {c : Context} {st last : Store} {e f : Env}
  {w t u : World S} {a b : Calendars} {x : Binding} {xs : List Action}
  {i j : ObjectId} {v : DateValue} {k : Key} {strict : Bool} {d : Amount}
  {call : Call} {mode : Save}

inductive Acquired (strict : Bool) (r : Host) (c : Context) (e : Env)
    (w : World S) (a : Calendars) (i : ObjectId) (v : DateValue) :
    Source → World S → Calendars → Prop where
  | date {start t b} : TemporalMove.Made strict r.prior c e start w a i v t b →
      Acquired strict r c e w a i v (.date start) t b
  | alias {k : Key} : bound e k (.object i) → At r.host c.p v w a i →
      Acquired strict r c e w a i v (.alias k) w a

theorem acquired (strict : Bool) {src : Source} (s : State r.prior c st e w a)
    (ok : acquire c st src = some v) :
    ∃ i t b, Acquired strict r c e w a i v src t b ∧ Shift.Valid c.p.system c.p.kind v ∧
      At r.host c.p v t b i ∧ Extension w a t b := by
  cases src with
  | date start =>
    obtain ⟨i,t,b,made,good,entry,ex⟩ := TemporalMove.made (x := start) strict s ok
    exact ⟨_,_,_,.date made,good,entry,ex⟩
  | alias k =>
    obtain ⟨i,read,good,entry⟩ := s.priorDate (k := k) ok
    exact ⟨_,_,_,.alias read entry,good,entry,same (World.unchanged _) _⟩

def Bound (strict : Bool) (r : Host) (c : Context) (e : Env)
    (w : World S) (a : Calendars) (x : Binding) (f : Env) (t : World S) (b : Calendars) :=
  ∃ i v, Acquired strict r c e w a i v x.source t b ∧
    Initialized (.script strict) e x.name (.object i) f

theorem bindDate (strict : Bool) (s : State r.prior c st e w a)
    (sc : Scope e (.plain x::xs)) (ok : acquire c st x.source = some v) :
    ∃ f t b, Bound strict r c e w a x f t b ∧ Extension w a t b ∧
      Scope f xs ∧ State r.prior c (st.insert x.name (.date v)) f t b := by
  obtain ⟨i,t,b,got,valid,entry,ex⟩ := acquired strict s ok
  have p : Pending e (x.name :: names xs) := sc.1
  obtain ⟨f,init,rest⟩ := p.start (.script strict) (.object i)
  exact ⟨_,_,_,⟨i,v,got,init⟩,ex,⟨rest,globalAfterInit sc.2 p init⟩,
    (s.extend ex).add init ⟨valid,entry⟩⟩

end JsProof.Test262.TemporalInterval
