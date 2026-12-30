import Test262TemporalCalendarRenderOptions

/-!
Thread the slot map, heap and receiver through the constructor,
prototype lookup, supplied arguments, branded entry, and result binding.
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

def Supplied (r : Realm) (fn : ObjectId) (f : Family) (w : World S) (arg : V)
    (s : Show) : Plan → List V → World S → Prop
  | .json,args,t => args = [] ∧ s = .auto ∧ t = w
  | .ignored,args,t => args = [arg] ∧ s = .auto ∧ t = w
  | .showName val,args,t => ∃ j, args = [.object j] ∧ Supply r fn f (Plan.bag val) w s j t

theorem supplied (clean : Pristine r fn w) (arg : V) (ok : q.mode f = some s) :
    ∃ args t, Supplied r fn f w arg s q args t ∧ w.extendsHeap t := by
  cases q with
  | json => exact ⟨[],w,⟨rfl,(Option.some.inj ok).symm,rfl⟩,World.unchanged _⟩
  | ignored => exact ⟨[arg],w,⟨rfl,(Option.some.inj ok).symm,rfl⟩,World.unchanged _⟩
  | showName val =>
    obtain ⟨j,t,made,grow⟩ := supply (b := Plan.bag val) (f := f) clean ok
    exact ⟨_,t,⟨j,rfl,made⟩,grow⟩

structure Applied (strict : Bool) (r : Realm) (fn : ObjectId) (f : Family) (q : Plan)
    (c : Slots) (v : Payload) (s : Show) (w : World S) (i : ObjectId)
    (arg : V) (out : Text) (t : World S) : Prop where
  lookup : ∀ call, Get call w.heap i (key q.method.name) (.object i) 2 (.normal (.object r.fn),w.heap)
  callable : r.calls r.fn = true
  receiver : Saved r t v i
  printed : ∃ args, Supplied r fn f w arg s q args t ∧
    invoke q f c t i args = some (.normal (text out),t.heap)
  constant : Bound strict "result" (text out)

theorem apply_call (strict : Bool) (live : Live r q.method v.family w) (clean : Pristine r fn w)
    (saved : Saved r w v i) (tag : c i = some n) (arg : V) (mode : q.mode v.family = some s)
    {out : Text} (correct : display n s v = some out) :
    ∃ t, Applied strict r fn v.family q c v s w i arg out t ∧ w.extendsHeap t := by
  obtain ⟨args,t,supply,grow⟩ := supplied clean arg mode
  have kept := saved.keep grow
  obtain ⟨o,proto,own⟩ := live.method
  obtain ⟨_,_,_,_,node⟩ := saved.ready
  exact ⟨t,⟨fun _ => ⟨_,Search.parent node rfl rfl (.own proto own),Objects.Read.data⟩,
    live.callable,kept,⟨args,supply,reads_slot kept tag mode correct _⟩,
    TemporalStringPrecision.bound _ _ _⟩,grow⟩

def Step (strict : Bool) (h : CalendarId.Host) (r : Realm) (fn : ObjectId) (p : Program)
    (v : Payload) (s : Show) (arg : V) (x : Row) (c : Slots) (w : World S) (d : Slots) (t : World S) :=
  ∃ i u, Created strict h r p v c w x.calendar i u ∧ d = attach c i x.calendar ∧
    Applied strict r fn p.family p.plan d v s u i arg x.expected t

theorem step (strict : Bool) (env : Intl h) (ok : Checked p v s) (arg : V)
    (live : Live r p.plan.method p.family w) (clean : Pristine r fn w)
    (c : Slots) (correct : display x.calendar s v = some x.expected) :
    ∃ d t, Step strict h r fn p v s arg x c w d t ∧ w.extendsHeap t := by
  obtain ⟨i,u,made,grow⟩ := create strict env live ok c x.calendar
  have family : v.family = p.family := ok.source.2.2.1
  have mode := ok.mode
  rw [← family] at live mode
  obtain ⟨t,result,ext⟩ := apply_call strict (live.keep grow) (clean.more grow)
    made.saved made.tag arg mode correct
  rw [family] at result
  exact ⟨_,t,⟨i,u,made,rfl,result⟩,World.append grow ext⟩

end JsProof.Test262.TemporalCalendarRender
