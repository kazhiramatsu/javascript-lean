import ObjectRegExpExecAccept
import Test262RegExpStrictResetRead
import Test262GeneratorMetaRealm
import Test262RegExpMatchesRead

/-! Expose String and RegExp protocol intrinsics together with
Symbol.iterator and TypeError. The object literal has its own exec
method. A returned function expression allocates its ordinary
prototype and own constructor link only when the method runs. -/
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

def initial : World :=
  let h := RegExpStrictReset.initial
  let o := (h.node symbolId).getD {}
  h.setNode symbolId (o.put (key "iterator") (.data (.symbol Symbols.Constant.iterator.id)
    false false false))

def testPath : List Lookup :=
  [RegExpModifier.ctorName,RegExpModifier.proto,
   RegExpCursor.Method.test.lookup StringFlags.prototype,
   ⟨RegExpCursor.testId,key "call",.object callId⟩]

def matchPath := RegExpProtocol.Kind.matches.loan
def iteratorPath := RegExpMatch.symbol "iterator" Symbols.Constant.iterator.id

theorem linked :
    Resolved initial testPath ∧ Resolved initial matchPath ∧ Resolved initial iteratorPath ∧
    RegExpStrictReset.kind.Read initial :=
  ⟨resolved rfl,resolved rfl,resolved rfl,Lookup.read rfl⟩

def ordinary (i : ObjectId) :=
  GeneratorMeta.fn functionPrototype "" 0 [GeneratorMeta.link (i+1) true]

def home (i : ObjectId) := proto 0 [GeneratorMeta.hidden "constructor" (.object i) true]

def allocate (h : World) : ObjectId × World :=
  let (i,t) := h.allocate (ordinary h.nodes.length)
  (i,(t.allocate (home i)).2)

structure Fresh (h : World) (i : ObjectId) (t : World) : Prop where
  method : h.node i = none
  allocated : t.node i = some (ordinary i)
  prototype : t.node (i+1) = some (home i)
  link : (ordinary i).own (key "prototype") = some (.data (.object (i+1)) true false false)
  back : (home i).own (key "constructor") = some (.data (.object i) true false true)

theorem fresh (h : World) : Fresh h (allocate h).1 (allocate h).2 := by
  let i := h.nodes.length
  let t := (h.allocate (ordinary i)).2
  refine ⟨h.allocate_fresh (ordinary i),Heap.allocate_preserves (h.node_allocate (ordinary i)) (home i),?_,rfl,rfl⟩
  have size : t.nodes.length = i+1 := by
    change (h.nodes ++ [ordinary i]).length = h.nodes.length+1
    rw [List.length_append]; rfl
  have installed := t.node_allocate (home i)
  change (t.allocate (home i)).2.node t.nodes.length = _ at installed
  rw [size] at installed
  exact installed

inductive Result where
  | function
  | captured (v : Objects.Value)

def Result.produce (h : World) : Result → Objects.Value × World
  | .function => (.object (allocate h).1,(allocate h).2)
  | .captured v => (v,h)

def ops (fn : ObjectId) (result : Result) : Objects.RegExpMatches.Ops State :=
  {RegExpMatches.ops none [] with
    exec.strings.conversion.callable := fun _ v => decide (v = .object fn)
    exec.strings.conversion.call := fun h target _ _ =>
      if target = .object fn then
        some (.normal (result.produce h).1,(result.produce h).2)
      else none}

theorem returned {x : Result} (fn : ObjectId) (s : Text)
    (get : RegExpExec.Read (ops fn x).exec h i execKey (.normal (.object fn),t)) :
    RegExpExec.Executes (ops fn x).exec h i s
      (RegExpExec.accept (x.produce t).1 (x.produce t).2) := by
  refine RegExpExec.user_result get (decide_eq_true rfl) ?_
  change (if Objects.Value.object fn = .object fn then _ else none) = _
  rw [ite_eq_left rfl]

end JsProof.Test262.RegExpCallableResult
