import Test262TemporalDurationRejectInvoke

/-!
Allocate every element of the array of duration bags before starting
the first callback. The element read at index k is the object made at
step k, and intervening allocations preserve its data and slot state.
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

structure Item where
  shape : Shape
  id : ObjectId

def Item.view (x : Item) : V := .object x.id

inductive Gather (r : Realm) (fn : ObjectId) : World S → List Shape → List Item → World S → Prop where
  | nil : Gather r fn w [] [] w
  | more {a xs j rest w u t} : Made r fn w a j u → Gather r fn u xs rest t →
      Gather r fn w (a::xs) (⟨a,j⟩::rest) t

def Complete (r : Realm) (fn : ObjectId) (c : Call) (f : Fault) (ys : List Item) (w : World S) :=
  ∀ y, y ∈ ys → Stored r fn w y.shape y.id ∧ outcome c.defaults y.shape.fields = some f

variable {S : Type} {r : Realm} {w t : World S} {s : Site} {e : TypeErrorInfo} {fn i j : ObjectId} {a : Shape} {ks : List Part} {xs : Fields} {d : Duration} {f : Fault} {c : Call} {x : V} {as : List Shape} {ys : List Item}

theorem gather (r : Realm) (fn : ObjectId) (w : World S)
    (ok : ∀ a, a ∈ as → outcome c.defaults a.fields = some f) :
    ∃ ys t, Gather r fn w as ys t ∧ ys.length = as.length ∧ Complete r fn c f ys t ∧
      w.extendsHeap t := by
  induction as generalizing w with
  | nil => exact ⟨[],w,.nil,rfl,(fun _ m => by cases m),World.unchanged w⟩
  | cons a rest ih =>
    obtain ⟨j,u,made,stored,ext⟩ := make r fn w a
    obtain ⟨tail,t,run,size,preserved,out⟩ := ih u fun b m => ok b (.tail _ m)
    refine ⟨_,_,.more made run,congrArg Nat.succ size,?_,World.append ext out⟩
    intro y mem
    cases mem with
    | head => exact ⟨stored.preserved out,ok a (.head _)⟩
    | tail _ later => exact preserved y later

def useItem (strict : Bool) (r : Realm) (e : TypeErrorInfo) (c : Call) (i : ObjectId)
    (f : Fault) (y : Item) (w t : World S) :=
  Invoke strict r e c i y.view none f w t

theorem alongItems (strict : Bool) (h : Context r e fn c i w)
    (ready : Complete r fn c f ys w) :
    TemporalInfinity.Along (useItem strict r e c i f) ys w := by
  intro y mem u ext
  obtain ⟨stored,ok⟩ := ready y mem
  exact invoke strict none (h.preserved ext) (.object (stored.preserved ext)) ok

end JsProof.Test262.TemporalDurationReject
