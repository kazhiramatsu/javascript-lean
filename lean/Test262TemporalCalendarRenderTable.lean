import Test262TemporalCalendarRenderCall

/-!
Each spread reads the argument vector produced by the matching
nested literal. The JSON variant allocates a real accessor object once,
before iteration. Only the ignored argument path can receive it.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarRender
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open TemporalJsonRender (Live Method)
open TemporalPrecision (Bag Pristine)
open TemporalStringPrecision (settings Resolved Saved Bound)
open TemporalFuture (calendarIndex literals)
open Objects.Temporal.CalendarRender (Name Show Intl display option)
open TemporalTypes (Available)

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {h : CalendarId.Host}
  {i j fn : ObjectId} {x y : Row} {p : Program} {v : Payload} {s : Show} {q : Plan}
  {l : List Literal} {n : Name} {b : Bag} {a : ObjectId} {c : Slots}

def Built (r : Realm) (w : World S) (x : Row) (i : ObjectId) (t : World S) :=
  ∃ j m, TemporalTypes.Literal r w (literals (suffix x.calendar)) j m ∧
    TemporalTypes.Literal r m (x.values j) i t

def Unpack (w : World S) (x : Row) (i : ObjectId) :=
  ∃ j, Available w i (x.values j).length 0 (x.values j) ∧
    TemporalCalendarInput.Spread w j (suffix x.calendar)

theorem build (r : Realm) (w : World S) (x : Row) :
    ∃ i t, Built r w x i t ∧ w.extendsHeap t ∧
      ∀ u, t.extendsHeap u → Unpack u x i := by
  have small : (literals (suffix x.calendar)).length ≤ Arrays.maxLength := by
    cases x.calendar <;> decide
  obtain ⟨j,m,args,xs,first⟩ := TemporalTypes.literal r w small
  have short : (x.values j).length ≤ Arrays.maxLength := by
    unfold Row.values
    rw [List.length_append,List.length_map]
    cases x.description <;> change _ + _ ≤ _ <;> first | exact (by decide : 2 ≤ Arrays.maxLength) | exact (by decide : 3 ≤ Arrays.maxLength)
  obtain ⟨i,t,pair,ys,second⟩ := TemporalTypes.literal r m short
  refine ⟨i,t,⟨j,m,args,pair⟩,World.append first second,?_⟩
  intro u ext
  exact ⟨j,ys.later ext,TemporalCalendarInput.spread (xs.later (World.append second ext))⟩

def getter (r : Realm) (g : ObjectId) : Object :=
  ({prototype := some r.objectProto} : Object).put (key "calendarName") (.accessor (some g) none true true)

def Install (r : Realm) (w : World S) (q : Plan) (arg : V) (t : World S) :=
  match q with
  | .ignored =>
    ∃ (g i : ObjectId) (m : World S) (node : Object), g = w.heap.nodes.length ∧ m = w.push {} none ∧ i = m.heap.nodes.length ∧
      t = m.push (getter r g) none ∧ arg = Value.object i ∧ t.heap.node i = some node ∧
      node.own (key "calendarName") = some (Descriptor.accessor (some g) none true true)
  | _ => arg = Value.undef ∧ t = w

theorem install (r : Realm) (w : World S) (q : Plan) :
    ∃ arg t, Install r w q arg t ∧ w.extendsHeap t := by
  cases q with
  | ignored =>
    let g := w.heap.nodes.length
    let m := w.push {} none
    obtain ⟨_,node,_,ext⟩ := World.push_state m (getter r g) none
    exact ⟨Value.object m.heap.nodes.length,m.push (getter r g) none,⟨g,m.heap.nodes.length,m,getter r g,rfl,rfl,rfl,rfl,rfl,node,Object.own_put _ _ _⟩,
      World.append (World.push_preserves _ _ _) ext⟩
  | _ => exact ⟨Value.undef,w,⟨rfl,rfl⟩,World.unchanged w⟩

def Table (r : Realm) (p : Program) (y : Row) (w : World S) (i j a : ObjectId)
    (arg : V) (t : World S) :=
  ∃ b d m, Built r w p.first i b ∧ Built r b y j d ∧
    TemporalTypes.Literal r d [.object i,.object j] a m ∧ Install r m p.plan arg t

theorem table (r : Realm) (w : World S) (p : Program) (y : Row) :
    ∃ i j a arg t, Table r p y w i j a arg t ∧ w.extendsHeap t ∧
      Available t a 2 0 [.object i,.object j] ∧
      (∀ u, t.extendsHeap u → Unpack u p.first i) ∧
      (∀ u, t.extendsHeap u → Unpack u y j) := by
  obtain ⟨i,b,one,grow,xi⟩ := build r w p.first
  obtain ⟨j,d,two,ext,yj⟩ := build r b y
  obtain ⟨a,m,rows,seen,add⟩ := TemporalTypes.literal (vs := [.object i,.object j]) r d (by decide : 2 ≤ Arrays.maxLength)
  obtain ⟨arg,t,options,ok⟩ := install r m p.plan
  have end_d := World.append add ok
  have end_b := World.append ext end_d
  exact ⟨i,j,a,arg,t,⟨b,d,m,one,two,rows,options⟩,World.append grow end_b,seen.later ok,
    fun _ e => xi _ (World.append end_b e),fun _ e => yj _ (World.append end_d e)⟩

end JsProof.Test262.TemporalCalendarRender
