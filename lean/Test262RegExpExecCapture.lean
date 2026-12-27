import Test262RegExpExecNext

/-! The result object, getter and capture are installed once. Each
read of entry 0 allocates a distinct object with a fresh ordinary
toString method. A bare receiver capture cannot affect any property. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpExecReuse
open Objects
open Values (Text)
open RegExpActions
open StringScripts (World State proto)

structure Capture where
  saved : String
  result : ObjectId

def write (c : Capture) (h : World) (i : ObjectId) : World :=
  {h with extra.locals := ⟨c.saved,.object i,false⟩ :: h.extra.locals}

def callback : Callback Capture := fun c h i _ =>
  some (.normal (.object c.result),write c h i)

def captured (c : Capture) (h : World) : Option Objects.Value := do
  let b :: _ := h.extra.locals | none
  if b.name = c.saved ∧ b.counter = false then return b.value
  none

theorem captures (c : Capture) (h : World) (i j : ObjectId) (s : Text) :
    call (some (j,c)) callback h (.object j) (.object i) [.primitive (.text s)] =
      some (.normal (.object c.result),write c h i) ∧
    captured c (write c h i) = some (.object i) ∧ (write c h i).nodes = h.nodes := by
  refine ⟨(call_exact callback c h j i s).2,?_,rfl⟩
  unfold captured write
  dsimp only
  rw [ite_eq_left (And.intro rfl rfl)]
  rfl

def body (s : Text) : StringScripts.Body := ⟨none,.give (.atom (.datum (.text s)))⟩

def converted (s : Text) (h : World) : Objects.Value × World :=
  let (fn,t) := h.allocate {}
  let (i,u) := t.allocate (proto 0 [(Conversion.toStringKey,.fresh (.object fn))])
  (.object i,{u with extra.bodies := (fn,body s) :: h.extra.bodies})

theorem converted_object (s : Text) (h : World) :
    StringScripts.evaluate (.object [(Conversion.toStringKey,.method (body s))]) h =
      some (converted s h) := rfl

structure Plan where
  id : ObjectId
  capture : Capture
  source : StringFlags.Realm

def prepare (x : Input) (saved : String) : Plan :=
  let (fn,h) := x.create.heap.allocate (proto RegExpIterator.functionPrototype)
  let (i,t) := h.allocate (proto 0 [(RegExpExec.zeroKey,.accessor (some fn) none true true)])
  ⟨fn,⟨saved,i⟩,{x.create with heap := t}⟩

theorem own_entry (x : Input) (saved : String) :
    let p := prepare x saved
    p.source.heap.node p.capture.result =
      some (proto 0 [(RegExpExec.zeroKey,.accessor (some p.id) none true true)]) :=
  Heap.node_allocate _ _

def read (p : Plan) (s : Text) (scope : StringFlags.Scope) : Calls State := fun fn v args h =>
  if fn = p.id then
    let (i,t) := converted s h
    (.normal i,t)
  else StringFlags.getter scope fn v args h

theorem returned_fresh (p : Plan) (s : Text) (scope : StringFlags.Scope) (h : World) :
    read p s scope p.id (.object p.capture.result) [] h =
      (.normal (converted s h).1,(converted s h).2) := by
  rw [read,ite_eq_left rfl]

def ops (p : Plan) (s : Text) (handler : Handler Capture) : RegExpExec.Ops State :=
  {operations handler callback with getter := read p s handler.realm.scope}

end JsProof.Test262.RegExpExecReuse
