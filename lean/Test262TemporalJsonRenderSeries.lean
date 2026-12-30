import Test262TemporalJsonRenderProxy

/-!
Year-format Scripts initialize one mutable lexical binding and then
assign each new object to the same name. The call reads that binding
and preserves the receiver's heap for the following statement.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalJsonRender
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {m : Method}
  {i a : ObjectId} {x : Row} {xs : List Row} {p : Program}
open TopLevel (Env)

def update (strict : Bool) (s : Env) (old : Option V) (i : ObjectId) : Option Env :=
  match old with
  | none => s.initialize (key "instance") (.object i)
  | some _ => s.assign (.script strict) (key "instance") (.object i)

inductive Series (strict : Bool) (r : Realm) (m : Method) (f : Family) :
    World S → Env → Option V → List Row → World S → Prop where
  | done {w : World S} {s old} : Series strict r m f w s old [] w
  | next {w t u : World S} {s old later} {x : Row} {xs : List Row} {i : ObjectId} :
      Constructed r f w x i t → update strict s old i = some later →
      later.read (.script strict) (key "instance") = some (.object i) →
      Printed r m f t x i → invoke m f t i [] = some (.normal (text x.expected),t.heap) →
      Series strict r m f t later (some (.object i)) xs u →
      Series strict r m f w s old (x::xs) u

theorem series (strict : Bool) (live : Live r m f w) (ok : xs.all (Row.check f) = true)
    (env : Env) (old : Option V) :
    ∃ t, Series strict r m f w (env.push (key "instance") ⟨old,true⟩) old xs t ∧ w.extendsHeap t := by
  induction xs generalizing w env old with
  | nil => exact ⟨w,.done,World.unchanged _⟩
  | cons x xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨one,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨i,t,made,item,ext⟩ := construct live one
    let s := env.push (key "instance") ⟨old,true⟩
    have put : update strict s old i =
        some (s.push (key "instance") ⟨some (.object i),true⟩) := by
      dsimp only [s]
      cases old with
      | none => exact TopLevel.initialize_head env (key "instance") (.object i) true
      | some v => exact TopLevel.assign_head env (key "instance") (.script strict) v (.object i)
    have next := live.keep ext
    have done := print_row next item
    obtain ⟨u,rest,kept⟩ := ih next tail s (some (.object i))
    refine ⟨u,.next made put ?_ done (done.output [] (.inr rfl)) rest,World.append ext kept⟩
    rw [TopLevel.read_head]

def Reassign (strict : Bool) (r : Realm) (m : Method) (f : Family)
    (w : World S) (xs : List Row) (t : World S) :=
  ∃ s, (Env.mk {} []).declare (.script strict) (key "instance") .mutable = some s ∧
    s.read (.script strict) (key "instance") = none ∧ Series strict r m f w s none xs t ∧
    w.extendsHeap t

theorem reassign (strict : Bool) (live : Live r m f w) (ok : xs.all (Row.check f) = true) :
    ∃ t, Reassign strict r m f w xs t := by
  obtain ⟨t,rows,ext⟩ := series strict live ok (Env.mk {} []) none
  refine ⟨t,_,rfl,?_,rows,ext⟩
  rw [TopLevel.read_head]
  rfl

end JsProof.Test262.TemporalJsonRender
