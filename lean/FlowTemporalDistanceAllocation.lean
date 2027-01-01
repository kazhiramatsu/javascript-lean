import FlowTemporalDistanceCall

/-!
Direct computation of allocations from concrete operands, with no
candidate output. Every use of the field bag, options, argument copy
and duration writes the next fresh cell. Calendars change only on date
creation. Named operands alias their original objects.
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

open TemporalMove (Operand)
open TemporalBoundary (Start)
variable {op : Operand Start} {y : Start}

def build (r : Host) (c : Context) (y : Start) (v : DateValue)
    (w : World S) (a : Calendars) : Option (ObjectId × World S × Calendars) := do
  let src := TemporalBoundary.source c.p y.fields
  let u := w.push (TemporalTypes.build r.prior.base (TemporalMerge.bag src)) none
  let (i,t) ← u.create r.prior.prototype (v.payload c.p.kind)
  return (i,t,TemporalMerge.put a i c.p.system)

theorem built (ok : TemporalMove.Made strict r.prior c e y w a i v t b) :
    build r c y v w a = some (i,t,b) := by
  obtain ⟨j,u,argv,bag,_,create,_⟩ := ok.fields
  have eq := bag.made.2.2
  subst u
  unfold build
  dsimp only
  rw [create,ok.calendarSlot]
  rfl

def operand (strict : Bool) (r : Host) (c : Context) (e : Env) (op : Operand Start)
    (v : DateValue) (w : World S) (a : Calendars) : Option (ObjectId × World S × Calendars) :=
  match op with
  | .named k => do
    let .object i ← e.read (.script strict) k | none
    return (i,w,a)
  | .inlineValue y => build r c y v w a

theorem operand_exact (ok : TemporalMove.Receiver strict r.prior c e w a i v t b op) :
    operand strict r c e op v w a = some (i,t,b) := by
  cases op with
  | named k =>
    obtain ⟨read,rfl,rfl⟩ := ok
    rw [operand,read]
    rfl
  | inlineValue y => exact built ok

def output (r : Host) (c : Context) (x : Call) (z : DateValue) (d : Shift.Amount)
    (w : World S) (a : Calendars) : Option (World S × Calendars) := do
  let m := w.push (TemporalDistance.request.bag r.base x.largest) none
  let (j,u) ← m.create r.prototype (z.payload c.p.kind)
  let (_,t) ← u.create (fun _ => r.prior.durationProto) (.duration d.duration)
  return (t,TemporalMerge.put a j c.p.system)

theorem output_exact (ok : TemporalDistance.Returns r c i j v z w a x d t b) :
    output r c x z d w a = some (t,b) := by
  obtain ⟨_,_,_,_,_,_,rfl,rfl,_,_,_,_,_,copy,_,_,span,_⟩ := ok.entered
  unfold output
  dsimp only
  rw [copy.create]
  dsimp only [Bind.bind,Option.bind]
  rw [span.create,copy.new]
  rfl

end JsProof.Test262.TemporalDistanceComposition
