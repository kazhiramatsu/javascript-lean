import FlowTemporalMatrixStatement
import Test262TemporalDistance

/-!
Access a named date or construct one inline. The second operand is
evaluated in the world left by the first, after resolving the method.
The two method probes precede all second-operand allocations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDistanceComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalDistance (Action)
variable {xs ys : List Action} {x : Call}

abbrev Plan := TemporalDense.Program

open TemporalMove (Operand)
open TemporalBoundary (Start)
open TemporalDistance (method)

def receiver (strict : Bool) (r : Host) (c : Context) (e : Env)
    (x : Operand Start) (i : ObjectId) (v : DateValue) : Plan S :=
  match x with
  | .named k => see strict e k (.object i) skip
  | .inlineValue y => TemporalMatrixComposition.date strict r c e y i v

theorem receiver_iff {y : Operand Start} :
    Pass (receiver strict r c e y i v) w a t b ↔
      TemporalMove.Receiver strict r.prior c e w a i v t b y := by
  cases y with
  | named k =>
    rw [receiver,see_iff,skip_iff,TemporalMove.Receiver]
    exact and_congr Iff.rfl (and_congr eq_comm eq_comm)
  | inlineValue y => exact TemporalMatrixComposition.date_iff

def invoke (strict : Bool) (r : Host) (c : Context) (e : Env) (x : Call) (d : Shift.Amount) :
    Plan S :=
  choose fun i => choose fun v =>
  seq (receiver strict r c e x.first i v) <|
  before (fun u h => At r.host c.p v u h i) <|
  resolve strict r.root (r.member c.sub) (.method c.p.kind.family.name true (method c.sub)) <|
  before (fun _ _ => r.calls (r.member c.sub) = true) <|
  probe i (key (method c.sub)) (.object (r.member c.sub)) <|
  choose fun j => choose fun z =>
    seq (receiver strict r c e x.second j z)
      (TemporalMatrixComposition.invoke r c i j v z x d)

theorem invoke_iff : Pass (invoke strict r c e x d) w a t b ↔
    TemporalDistance.Invoked strict r c e w a x d t b := by
  rw [invoke,choose_iff]
  constructor
  · rintro ⟨i,rest⟩
    obtain ⟨v,run⟩ := choose_iff.mp rest
    obtain ⟨u,h,one,next⟩ := seq_iff.mp run
    rw [before_iff,resolve_iff,before_iff,probe_iff,choose_iff] at next
    obtain ⟨atOne,live,fn,read,j,last⟩ := next
    obtain ⟨z,tail⟩ := choose_iff.mp last
    obtain ⟨m,s,two,done⟩ := seq_iff.mp tail
    exact ⟨i,v,u,h,j,z,m,s,receiver_iff.mp one,atOne,live,fn,read,receiver_iff.mp two,
      TemporalMatrixComposition.invoke_iff.mp done⟩
  · rintro ⟨i,v,u,h,j,z,m,s,one,atOne,live,fn,read,two,last⟩
    refine ⟨i,choose_iff.mpr ⟨v,seq_iff.mpr ⟨u,h,receiver_iff.mpr one,?_⟩⟩⟩
    rw [before_iff,resolve_iff,before_iff,probe_iff,choose_iff]
    exact ⟨atOne,live,fn,read,j,choose_iff.mpr ⟨z,seq_iff.mpr
      ⟨m,s,receiver_iff.mpr two,TemporalMatrixComposition.invoke_iff.mpr last⟩⟩⟩

end JsProof.Test262.TemporalDistanceComposition
