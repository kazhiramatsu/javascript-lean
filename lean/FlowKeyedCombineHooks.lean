import FlowKeyedCombineNative

/-!
The native cursor reads only live entries. Calling has leaves the
cursor alone. The keys lookup resets it, next advances or closes
it, and the absence of return is verified on an early exit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedCombineComposition
open Values Objects Flow.Linear KeyedCombine
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedCombine.State} {i j : ObjectId} {v : V} {n : Native}
  {c : Call} {e : KeyedCombine.Expr} {fuel : Nat} {cmd : Cmd}
  {xs ys : List Cmd} {p : KeyedCombine.Program} {strict helpers : Bool}


def hasKey (s : KeyedCombine.State) (n : Native) (k : V) : Code Keyed.Cursor Bool :=
  (isolate n.other.entries
    (KeyedMethods.method s.reg n.other.kind n.recd.collection (.has k))).bind fun
    | (.normal (.primitive (.flag b)),_) => .done b
    | _ => .blocked "missing Boolean has result"

theorem has_eq (s : KeyedCombine.State) (n : Native) (k : V) (cur : Keyed.Cursor) :
    effect (hasKey s n k) cur = has s n cur k := by
  rw [hasKey,Flow.Linear.sequence,isolate_eq,KeyedMethods.method_eq,has,Keyed.run];rfl

def openKeys (s : KeyedCombine.State) (n : Native) : Code Keyed.Cursor Unit :=
  fetch (KeyedTable.verifyRead s.heap (KeyedIterator.iterProto n.other.kind) (key "next")
    (.object (KeyedIterator.nextId n.other.kind))) fun _ => .write (.openAt 0) (.done ())

def nextKey (n : Native) : Code Keyed.Cursor (Option V) :=
  .read fun cur =>
    match Keyed.advance n.other.entries cur with
    | .done => .write .closed (.done none)
    | .yield entry j => .write (.openAt j) (.done (some entry.key))

def finish (s : KeyedCombine.State) (n : Native) : Code Keyed.Cursor Unit :=
  fetch (KeyedTable.verifyRead s.heap (KeyedIterator.iterProto n.other.kind) (key "return") .undef)
    fun _ => .done ()

def actions (s : KeyedCombine.State) (n : Native) : KeyedSet.Actions Keyed.Cursor :=
  ⟨fun _ => n.self,hasKey s n,openKeys s n,nextKey n,finish s n⟩

theorem hooks (s : KeyedCombine.State) (n : Native) :
    KeyedSet.Models (actions s n) (nativeHooks s n) := by
  refine ⟨fun _ => rfl,has_eq s n,?_,?_,?_⟩
  · intro cur
    change store (openKeys s n) cur = keys s n
    rw [openKeys,store_fetch,keys];rfl
  · intro cur
    change effect (nextKey n) cur = pull n cur
    rw [nextKey,effect,pull]
    cases Keyed.advance n.other.entries cur <;> rfl
  · intro cur
    change store (finish s n) cur = close s n cur
    rw [finish,store_fetch,close];rfl

theorem early {k : V} {cur u last : Keyed.Cursor} {acc : Keyed.Table}
    (hit : Trace (nextKey n) cur (some k) u)
    (stop : Keyed.Combine.breaks c.op k n.self = true)
    (ran : Trace (KeyedSet.tick (actions s n) c.op (.pull acc))
      cur (.done (.truth false)) last) :
    ClassBoxed.Data s.heap (KeyedIterator.iterProto n.other.kind) (key "return") .undef ∧ last = u := by
  have closedStep : Trace (finish s n) u () last :=
    (KeyedSet.close_reached (m := actions s n) hit stop).mp ran
  apply closed (s := s) (n := n)
  exact ((hooks s n).close u).symm.trans (store_trace.mp closedStep)

end JsProof.Test262.KeyedCombineComposition
