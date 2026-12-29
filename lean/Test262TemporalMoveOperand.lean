import Test262TemporalMoveMake

/-!
The receiver expression runs before property lookup. The argument
runs later and can allocate a Duration. A variable read preserves
object identity and cannot run a hidden initializer.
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
open TemporalBoundary (NewSpan newSpan)
variable {strict : Bool} {op : Operand Start} {amt : Operand Amount}

def Receiver (strict : Bool) (r : Host) (c : Context) (e : Env)
    (w : World S) (a : Calendars) (i : ObjectId) (v : DateValue)
    (t : World S) (b : Calendars) : Operand Start → Prop
  | .named k => e.read (.script strict) k = some (.object i) ∧ w = t ∧ a = b
  | .inlineValue x => Made strict r c e x w a i v t b

def Constructed (strict : Bool) (r : Host) (d : Amount) (w : World S)
    (i : ObjectId) (t : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.duration (.ctor "Duration") ∧
  NewSpan r d w i t

def Argument (strict : Bool) (r : Host) (e : Env) (w : World S)
    (i : ObjectId) (d : Amount) (t : World S) : Operand Amount → Prop
  | .named k => e.read (.script strict) k = some (.object i) ∧ w = t
  | .inlineValue y => d = y ∧ Constructed strict r y w i t

theorem receiver (strict : Bool) (s : State r c st e w a) (ok : left c st op = some v) :
    ∃ i t b, Receiver strict r c e w a i v t b op ∧ Shift.Valid c.p.system c.p.kind v ∧
      At r.host c.p v t b i ∧ Extension w a t b := by
  cases op with
  | inlineValue => exact made strict s ok
  | named =>
    obtain ⟨i,ref,valid,atI⟩ := s.priorDate ok
    exact ⟨i,w,a,⟨(ref.read _).1,rfl,rfl⟩,valid,atI,same (World.unchanged _) _⟩

theorem construct (strict : Bool) (s : State r c st e w a) (ok : d.duration.valid) :
    ∃ i t, Constructed strict r d w i t ∧ Span r d t i ∧ Extension w a t a := by
  obtain ⟨i,t,new⟩ := newSpan r w (d := d) ok
  exact ⟨i,t,⟨(s.live.resolved strict c.sub).2.1,new⟩,new.span,same new.kept a⟩

theorem argument (strict : Bool) (s : State r c st e w a) (ok : right st amt = some d) :
    ∃ i t, Argument strict r e w i d t amt ∧ Span r d t i ∧ Extension w a t a := by
  cases amt with
  | named =>
    obtain ⟨i,ref,atI⟩ := s.priorDuration ok
    exact ⟨i,w,⟨(ref.read _).1,rfl⟩,atI,same (World.unchanged _) _⟩
  | inlineValue y =>
    rw [right] at ok
    split at ok
    · next valid =>
      cases ok
      obtain ⟨i,t,new,span,ex⟩ := construct strict s (d := d) valid
      exact ⟨i,t,⟨rfl,new⟩,span,ex⟩
    · contradiction

end JsProof.Test262.TemporalMove
