import Test262TemporalDurationRejectConvert

/-!
Evaluation of each argument precedes the brand check. A Symbol call
increments the supply. A literal object gets a fresh identity. An array
callback instead uses the existing identity at the current position.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalDurationReject
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)

inductive Argument where
  | basic (v : Values.Datum)
  | symbol
  | fresh (a : Shape)
  deriving Lean.ToExpr

def expected (c : Call) : Argument → Option Fault
  | .basic v => primitive c.updates v
  | .symbol => some .type
  | .fresh a => outcome c.defaults a.fields

inductive Evaluate (r : Realm) (fn : ObjectId) (w : World S) :
    Argument → V → World S → Prop where
  | basic {v} : Evaluate r fn w (.basic v) (.primitive v) w
  | symbol : Evaluate r fn w .symbol (.symbol w.symbol) {w with symbol := w.symbol+1}
  | fresh {a j t} : Made r fn w a j t → Evaluate r fn w (.fresh a) (.object j) t

inductive Prepared (r : Realm) (fn : ObjectId) (w : World S) : Argument → V → Prop where
  | basic {v} : Prepared r fn w (.basic v) (.primitive v)
  | symbol {n} : Prepared r fn w .symbol (.symbol n)
  | object {a j} : Stored r fn w a j → Prepared r fn w (.fresh a) (.object j)

variable {S : Type} {r : Realm} {w t : World S} {s : Site} {e : TypeErrorInfo} {fn i j : ObjectId} {a : Shape} {ks : List Part} {xs : Fields} {d : Duration} {f : Fault} {c : Call} {x : V} {arg : Argument}

theorem Prepared.later (h : Prepared r fn w arg x) (ext : w.extendsHeap t) :
    Prepared r fn t arg x := by
  cases h with
  | basic => exact .basic
  | symbol => exact .symbol
  | object h => exact .object (h.preserved ext)

theorem evaluate (r : Realm) (fn : ObjectId) (w : World S) (arg : Argument) :
    ∃ x t, Evaluate r fn w arg x t ∧ Prepared r fn t arg x ∧ w.extendsHeap t := by
  cases arg with
  | basic => exact ⟨_,_,.basic,.basic,World.unchanged w⟩
  | symbol => exact ⟨_,_,.symbol,.symbol,World.unchanged w⟩
  | fresh a =>
    obtain ⟨j,t,made,obj,ext⟩ := make r fn w a
    exact ⟨_,_,.fresh made,.object obj,ext⟩

theorem failure (h : Context r e fn c i w) (ready : Prepared r fn w arg x)
    (ok : expected c arg = some f) : Failure w c i x f := by
  cases ready with
  | basic => exact .primitive (primitive_fails ok)
  | symbol => cases ok; exact .symbol
  | object obj => exact from_object h obj ok

def options (r : Realm) (v : Text) :=
  TemporalBrand.record r.toRealm "overflow" (.text v) none

inductive Arguments (r : Realm) (w : World S) (x : V) : Option Text → List V → World S → Prop where
  | one : Arguments r w x none [x] w
  | two {v} : Arguments r w x (some v) [x,.object w.heap.nodes.length] (w.push (options r v) none)

theorem arguments (r : Realm) (w : World S) (x : V) (v : Option Text) :
    ∃ args u, Arguments r w x v args u ∧ w.extendsHeap u := by
  cases v with
  | none => exact ⟨_,_,.one,World.unchanged w⟩
  | some v => exact ⟨_,_,.two,(World.push_state w (options r v) none).2.2.2⟩

end JsProof.Test262.TemporalDurationReject
