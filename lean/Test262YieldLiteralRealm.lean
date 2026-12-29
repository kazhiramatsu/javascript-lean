import Test262YieldLiteralValue
import Test262GeneratorMethodState

/-!
A shared realm holds the regular expression, a fresh object sent to
the suspended generator, and ordinary result objects. The generator's
prototype inherits next. All observations use real Get, including the
test and exec lookups on the yielded RegExp.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldLiteral
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMethod (Reply)
open StringScripts (World)
open JsProof.Test262.RegExpContext (invoke project Invoked invoked)

structure Memory where
  realm : StringFlags.Realm
  nextFn : ObjectId
  iterator : ObjectId
  sent : V
  pattern : Option ObjectId := none
  assigned : V := .undef
  complete : Bool

def idle (initial : Bool) : Memory :=
  let plain : Object := { prototype := some 0 }
  let (fn,h) := Test262.RegExpContext.initial.allocate plain
  let (proto,h) := h.allocate (plain.put (key "next") (.data (.object fn) true false true))
  let (base,h) := h.allocate { prototype := some proto }
  let (i,h) := h.allocate { prototype := some base }
  {realm := ⟨h,{}⟩,nextFn := fn,iterator := i,sent := .undef,complete := initial}

def sent (m : Memory) : Memory :=
  let (i,h) := m.realm.heap.allocate { prototype := some 0 }
  {m with realm := {m.realm with heap:=h},sent := .object i}

def start (p : Plan) :=
  let m := idle p.initial
  match p.form with
  | .regexp .. => sent m
  | .template .. => m

def make (m : Memory) (v : V) (done : Bool) : ObjectId × Memory :=
  let (i,t) := m.realm.heap.allocate (Reply.object ⟨v,done⟩)
  (i,{m with realm:={m.realm with heap:=t}})

def operand (m : Memory) : Form → V × Memory
  | .template .. => (.undef,m)
  | .regexp rx _ =>
    let (i,t) := StringFlags.create m.realm rx.flags
    (.object i,{m with realm:=t,pattern:=some i})

theorem created (m : Memory) (rx : Test262.RegExpContext.Literal) (s : Text) :
    let v := operand m (.regexp rx s)
    ∃ i, v.1 = .object i ∧ v.2.pattern = some i ∧ m.realm.heap.node i = none ∧
      v.2.realm.heap.node i = some StringFlags.literal ∧
      StringFlags.original v.2.realm.scope i = some rx.flags := by
  have fresh := StringFlags.fresh m.realm rx.flags
  exact ⟨_,rfl,rfl,fresh.1,fresh.2.1,fresh.2.2.1⟩

def read (m : Memory) (i : ObjectId) (k : Key) :=
  (StringMutation.read m.realm.heap i k).map Prod.fst

theorem got {m i k v} (ok : read m i k = some v) :
    Get StringScripts.getter m.realm.heap i k (.object i) 3 (.normal v,m.realm.heap) := by
  cases hit : StringMutation.read m.realm.heap i k with
  | none => rw [read,hit] at ok;cases ok
  | some p =>
    obtain ⟨a,t⟩ := p
    obtain rfl := RegExpExecReuse.preserved hit
    rw [read,hit] at ok
    cases ok
    exact StringMutation.read_iff.mp hit

def test (m : Memory) (i : ObjectId) (rx : Test262.RegExpContext.Literal)
    (subject : Text) : Option (V × Memory) := do
  guard (decide (m.pattern = some i))
  guard (decide (StringFlags.original m.realm.scope i = some rx.flags))
  let (.normal a,h) ← invoke rx.rule i .test (.text subject) m.realm.heap | none
  return (project .test a,{m with realm:={m.realm with heap:=h}})

theorem tested {m i rx s v t} (ok : test m i rx s = some (v,t)) :
    m.pattern = some i ∧ StringFlags.original m.realm.scope i = some rx.flags ∧
    ∃ a, Invoked rx.rule i .test (.text s) m.realm.heap (.normal a,t.realm.heap) ∧
      v = flag a.isSome ∧ t.assigned = m.assigned ∧ t.complete = m.complete ∧ t.sent = m.sent := by
  obtain ⟨_,receiver,ok⟩ := unpack ok
  obtain ⟨_,flags,ok⟩ := unpack ok
  obtain ⟨⟨r,h⟩,call,ok⟩ := unpack ok
  cases r with
  | normal a =>
    cases ok
    exact ⟨of_decide_eq_true (guarded receiver),of_decide_eq_true (guarded flags),a,
      invoked call,rfl,rfl,rfl,rfl⟩
  | _ => cases ok
end JsProof.Test262.YieldLiteral
