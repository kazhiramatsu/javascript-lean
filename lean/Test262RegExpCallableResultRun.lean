import Test262RegExpCallableResultRealm

/-! A borrowed test call on an ordinary unbranded object. The
returned function has a fresh identity and is accepted as an
object before test converts the match result to a Boolean. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpCallableResult
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpTemplate (text)
open RegExpIterator (functionPrototype globalId callId symbolId)
open RegExpExec (execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)

def id := initial.nodes.length
def methodId := id + 1
def literal := proto 0 [(execKey,.fresh (.object methodId))]
def method := GeneratorMeta.fn functionPrototype "exec" 0
def bound := (initial.allocate literal).2
def ready := (bound.allocate method).2
def lib := ops methodId .function

structure Setup : Prop where
  newObject : initial.node id = none
  newMethod : bound.node methodId = none
  object : ready.node id = some literal
  callable : ready.node methodId = some method
  loan : Resolved ready testPath
  lookup : RegExpExec.Read lib.exec ready id execKey (.normal (.object methodId),ready)
  noBrand : lib.exec.branded ready id = false

theorem setup : Setup :=
  ⟨initial.allocate_fresh literal,bound.allocate_fresh method,
    Heap.allocate_preserves (initial.node_allocate literal) method,
    bound.node_allocate method,resolved rfl,RegExpExec.read_iff.mp rfl,rfl⟩

theorem executes (s : Text) :
    RegExpExec.Executes lib.exec ready id s
      (.normal (some (allocate ready).1),(allocate ready).2) :=
  returned (x := .function) methodId s setup.lookup

theorem success (ok : Strings.allowed s = true) :
    RegExpUnit.test lib.exec ready (.object id) (text s) =
      some (.normal true,(allocate ready).2) :=
  RegExpExec.test_returned (lib := lib) ok (executes s)

structure Program where
  subject : Text
  answer : Bool
  deriving Lean.ToExpr

def check (p : Program) := Strings.allowed p.subject &&
  match RegExpUnit.test lib.exec ready (.object id) (text p.subject) with
  | some (.normal b,_) => Harness.same (.flag b) (.flag p.answer)
  | _ => false

structure Verified (p : Program) : Prop where
  prepared : Setup
  object : Fresh ready (allocate ready).1 (allocate ready).2
  exec : RegExpExec.Executes lib.exec ready id p.subject
    (.normal (some (allocate ready).1),(allocate ready).2)
  test : RegExpUnit.test lib.exec ready (.object id) (text p.subject) =
    some (.normal true,(allocate ready).2)
  assertion : Harness.same (.flag true) (.flag p.answer) = true

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨valid,equal⟩ := Bool.and_eq_true_iff.mp ok
  rw [success valid] at equal
  exact ⟨setup,fresh ready,executes _,success valid,equal⟩

end JsProof.Test262.RegExpCallableResult
