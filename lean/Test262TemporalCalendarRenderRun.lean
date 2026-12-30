import Test262TemporalCalendarRenderTable

/-!
Iteration reads the dense table at the current heap on every step,
including the terminating length read. Each iteration destructures the
corresponding row and spreads its own vector into a fresh constructor.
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

def Walk (strict : Bool) (h : CalendarId.Host) (r : Realm) (fn : ObjectId)
    (p : Program) (v : Payload) (s : Show) (y : Row)
    (c : Slots) (w : World S) (d : Slots) (t : World S) :=
  ∃ i j a arg start mid next,
    Table r p y w i j a arg start ∧
    Reads start.heap a lengthKey (.primitive (.number (.ofNat 2))) ∧
    Reads start.heap a (indexKey 0) (.object i) ∧ Unpack start p.first i ∧
    Step strict h r fn p v s arg p.first c start next mid ∧
    Reads mid.heap a lengthKey (.primitive (.number (.ofNat 2))) ∧
    Reads mid.heap a (indexKey 1) (.object j) ∧ Unpack mid y j ∧
    Step strict h r fn p v s arg y next mid d t ∧
    Reads t.heap a lengthKey (.primitive (.number (.ofNat 2)))

theorem walk (strict : Bool) (env : Intl h) (ok : Checked p v s)
    (live : Live r p.plan.method p.family w) (clean : Pristine r fn w)
    (c : Slots) (second : p.second = some y) :
    ∃ d t, Walk strict h r fn p v s y c w d t ∧ w.extendsHeap t := by
  obtain ⟨i,j,a,arg,start,built,ext,slots,first,last⟩ := table r w p y
  obtain ⟨len,one⟩ := slots.2 start (World.unchanged _)
  obtain ⟨next,mid,used,grow⟩ := step strict env ok arg (live.keep ext)
    (clean.more ext) c (x := p.first) ok.first
  obtain ⟨again,two⟩ := slots.2 mid grow
  have e := World.append ext grow
  obtain ⟨d,t,result,more⟩ := step strict env ok arg (live.keep e) (clean.more e) next
    (x := y) (ok.second _ second)
  have done := (slots.2 t (World.append grow more)).1
  exact ⟨d,t,⟨i,j,a,arg,start,mid,next,built,len,one 0 _ rfl,first _ (World.unchanged _),
    used,again,two 1 _ rfl,last _ grow,result,done⟩,World.append e more⟩

def Executed (strict : Bool) (h : CalendarId.Host) (r : Realm) (fn : ObjectId)
    (p : Program) (c : Slots) (w : World S) (d : Slots) (t : World S) :=
  ∃ v s, Checked p v s ∧ w.extendsHeap t ∧
    match p.second with
    | none => Step strict h r fn p v s .undef p.first c w d t
    | some y => Walk strict h r fn p v s y c w d t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r fn} {w : World S} {h : CalendarId.Host} (c : Slots),
    Intl h → Live r p.plan.method p.family w → Pristine r fn w →
    ∃ d t, Executed strict h r fn p c w d t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r fn w h c env live clean
  obtain ⟨v,s,rows⟩ := checked ok
  cases two : p.second with
  | none =>
    obtain ⟨d,t,result,ext⟩ := step strict env rows .undef live clean c (x := p.first) rows.first
    refine ⟨d,t,v,s,rows,ext,?_⟩
    rw [two]
    exact result
  | some y =>
    obtain ⟨d,t,result,ext⟩ := walk strict env rows live clean c two
    refine ⟨d,t,v,s,rows,ext,?_⟩
    rw [two]
    exact result

end JsProof.Test262.TemporalCalendarRender
