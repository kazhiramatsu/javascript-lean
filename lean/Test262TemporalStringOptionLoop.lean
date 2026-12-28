import Test262TemporalStringOptionInvoke

/-!
An assertion failure cannot stand in for a successful invocation.
The seven caught exceptions precede the one successful call, whose
value and order of conversions are observed separately.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalConstruct (Input Literal)
open Values (Number Text)

open TemporalRound (Point Converted Held Created)
open TemporalTypes (Global TypeErrorInfo)
open TemporalOptions (Clean)
open Rounding (Mode)

variable {p : Program} {a b out : Point} {arg : Option Point} {m : Mode} {u : Text}
  {S : Type} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId} {w t v z : World S}
  {strict : Bool} {s : Sample}

variable {args : List V}

inductive Walk (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program) (a : Point)
    (arg : Option Point) (i : ObjectId) (args : List V) :
    List Sample → World S → World S → Prop where
  | nil {w : World S} : Walk strict r e p a arg i args [] w w
  | step {s xs w v z : _} : Throws strict r e p a arg i args s w v →
      Walk strict r e p a arg i args xs v z →
      Walk strict r e p a arg i args (s::xs) w z

theorem walk (strict : Bool) (g : Global r e p.site w) (clean : Clean r w)
    (ctx : Bound r w p a arg i args) (ok : CoerceOption.Valid p.plan p.input.family p.bag p.reply)
    (xs : List Sample) (all : ∀ s, s ∈ xs → s ∈ negatives) :
    ∃ t, Walk strict r e p a arg i args xs w t ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨w,.nil,World.unchanged _⟩
  | cons x xs ih =>
    obtain ⟨v,first,wv⟩ := throws strict g clean ctx ok (all x (.head xs))
    obtain ⟨t,rest,vt⟩ := ih (g.preserved wv) (clean.preserved wv) (ctx.later wv)
      (fun s mem => all s (.tail x mem))
    exact ⟨t,.step first rest,World.append wv vt⟩

def diagnostic (k : Field) : Event → String
  | .read hint => "get " ++ k.name ++ (match hint with | .string => ".toString" | .number => ".valueOf")
  | .invoke hint => "call " ++ k.name ++ (match hint with | .string => ".toString" | .number => ".valueOf")

def expected (k : Field) := ["get " ++ k.name ++ ".toString", "call " ++ k.name ++ ".toString"]

theorem errors : negatives.map (fun s => exception (fault s)) =
    [.range,.range,.range,.type,.range,.range,.range] := rfl

structure Returns (strict : Bool) (r : Realm) (p : Program) (a : Point) (arg : Option Point)
    (i : ObjectId) (args : List V) (m : Mode) (u : Text) (out : Point) (w t : World S) : Prop where
  body : ∃ z j, Entry strict r p a arg i args .observer w z ∧
    CoerceOption.Accepted p.plan p.bag p.reply ∧
    Created r z out j t ∧ t.internal j = some out.payload ∧
    Computes p m u a arg out
  events : Sample.observer.trace.map (diagnostic p.bag.field) = expected p.bag.field

theorem returns (strict : Bool) (g : Global r e p.site w) (clean : Clean r w)
    (ctx : Bound r w p a arg i args) (h : Checked p m u a arg out) :
    ∃ t, Returns strict r p a arg i args m u out w t ∧ w.extendsHeap t := by
  obtain ⟨z,call,wz⟩ := enter strict g clean ctx .observer
  have converted := CoerceOption.accepted h.order
  obtain ⟨j,t,made,result,zt⟩ := TemporalRound.create r z h.evaluation.valid
  exact ⟨t,⟨⟨z,j,call,converted,made,result.slot,h.evaluation⟩,rfl⟩,World.append wz zt⟩

end JsProof.Test262.TemporalStringOption
