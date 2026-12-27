import Test262ClassPrivateEvalActivation

/-!
The class methods and private slots use the existing heap machine.
The receiver for the first class is created only after the second class
has been evaluated. The second instance, when needed, is created after
the successful comparison.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateEval
open Values Objects

def receiver (st : Bool) (info : Fresh.ClassInfo) (w : Fresh.World) :
    Option (ObjectId × Fresh.World) :=
  if st then some (info.cls.ctor,w) else Fresh.create w info

def Receiver (st : Bool) (info : Fresh.ClassInfo) (w : Fresh.World)
    (id : ObjectId) (after : Fresh.World) : Prop :=
  if st then id = info.cls.ctor ∧ after = w else Fresh.Created w info id after

theorem supplied {st info w id after} (ok : receiver st info w = some (id,after)) :
    Receiver st info w id after := by
  cases st
  · exact Fresh.created ok
  · cases ok; exact ⟨rfl,rfl⟩

structure Pair where
  first : Fresh.ClassInfo
  second : Fresh.ClassInfo
  base : ObjectId
  state : Fresh.World
  deriving Repr

def Method.prepare (m : Method) : Option Pair := do
  let (first,w) ← Fresh.evaluate {} none [] none ⟨[m.slot,m.item],none⟩
  let (second,s) ← Fresh.evaluate w none [] none ⟨[m.other],none⟩
  let (id,after) ← receiver m.slot.isStatic first s
  return ⟨first,second,id,after⟩

def Method.Prepared (m : Method) (p : Pair) : Prop :=
  ∃ w s, Fresh.build {} none [] none ⟨[m.slot,m.item],none⟩ = some (p.first,w) ∧
    Fresh.build w none [] none ⟨[m.other],none⟩ = some (p.second,s) ∧
    p.first.cls.ctor < p.second.cls.ctor ∧
    p.first.env = [⟨p.first.cls.ctor,Fresh.names [m.slot,m.item]⟩] ∧
    Receiver m.slot.isStatic p.first s p.base p.state

theorem Method.prepared {m : Method} {p} (ok : m.prepare = some p) : m.Prepared p := by
  rw [prepare] at ok
  obtain ⟨⟨first,w⟩,a,ok⟩ := splitBind ok
  obtain ⟨⟨second,s⟩,b,ok⟩ := splitBind ok
  obtain ⟨⟨id,after⟩,made,ok⟩ := splitBind ok
  cases ok
  obtain ⟨x,live⟩ := Fresh.evaluated a
  have y := (Fresh.evaluated b).1
  have fresh : first.cls.ctor < second.cls.ctor := by rw [(Fresh.lexical y).1]; exact live
  exact ⟨w,s,x,y,fresh,(Fresh.lexical x).2.2.1,supplied made⟩

def Method.select (m : Method) (p : Pair) (w : Fresh.World) (key : String) :
    Option Fresh.Closure := do
  let method ← publicMethod w.heap p.base key
  let f ← lookup method w.functions
  if f.item = m.item ∧ f.ctx.owner = p.first.cls.ctor then some f else none

def Method.Selected (m : Method) (p : Pair) (w : Fresh.World) (key : String)
    (f : Fresh.Closure) : Prop :=
  ∃ method, publicMethod w.heap p.base key = some method ∧ lookup method w.functions = some f ∧
    f.item = m.item ∧ f.ctx.owner = p.first.cls.ctor

theorem Method.selected {m : Method} {p w key f} (ok : m.select p w key = some f) :
    m.Selected p w key f := by
  rw [select] at ok
  obtain ⟨method,found,ok⟩ := splitBind ok
  obtain ⟨closure,bound,ok⟩ := splitBind ok
  change (if closure.item = m.item ∧ closure.ctx.owner = p.first.cls.ctor then
    some closure else none) = some f at ok
  split at ok
  · rename_i yes
    cases ok
    exact ⟨method,found,bound,yes⟩
  · cases ok

def Method.activation (m : Method) (f : Fresh.Closure) (id : ObjectId) (args : List Datum) :
    Activation :=
  ⟨m.code,m.returns,f.ctx,id,arguments m.params args⟩

def Method.positive (m : Method) (p : Pair) : Option Fresh.World := do
  let f ← m.select p p.state m.name
  let (value,next) ← checkValue (m.activation f p.base m.args) p.state m.thenRead
  if value = m.expect then some next else none

def Method.Positive (m : Method) (p : Pair) (next : Fresh.World) : Prop :=
  ∃ f, m.Selected p p.state m.name f ∧
    Checked (m.activation f p.base m.args) p.state m.thenRead m.expect next

theorem Method.passed_positive {m : Method} {p next} (ok : m.positive p = some next) :
    m.Positive p next := by
  rw [positive] at ok
  obtain ⟨f,found,ok⟩ := splitBind ok
  obtain ⟨⟨value,after⟩,done,ok⟩ := splitBind ok
  change (if value = m.expect then some after else none) = some next at ok
  split at ok
  · rename_i same
    cases ok
    rw [same] at done
    exact ⟨f,selected found,checked done⟩
  · cases ok
end JsProof.Test262.Classes.PrivateEval
