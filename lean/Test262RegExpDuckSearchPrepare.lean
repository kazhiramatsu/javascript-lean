import Test262RegExpDuckDispatch

/-! Four scenarios share the receiver construction. The badIndex
object has a fail-fast valueOf. Every admitted unhooked matcher call
requires a numeric actual cursor, with no conversion of that object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.RegExpDuckSearch
open Objects
open Values (Text Number)
open StringScripts (World State proto)
open StringMatchIterator (ctor builtinExec)
open RegExpIterator (symbolId globalId functionPrototype)
open RegExpExec (lastKey execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpCopy (Pair Request copied Cloned cloned)
open RegExpExecMatrix (Signed Hook operations)
open PrimitiveHome (key)
open BoxedBrand (link)
open RegExpDuck (Instance construct Constructed constructed advances Advances advances_read
  Completed completed finished dispatch searchPaths)
open RegExpExecMatrix (setup Prepared prepared)
open RegExpMatchReject (put written)

structure Row where
  origin : RegExpModifier.Source
  cursor : Signed
  input : Text
  deriving Lean.ToExpr

def Row.request (r : Row) : Request := ⟨r.origin,none⟩
def Row.value (r : Row) := Objects.Value.primitive (.number r.cursor.value)

inductive Scenario where
  | basic
  | fixed
  | guarded
  | poison
  deriving Repr, Lean.ToExpr

def Scenario.setup : Scenario → RegExpExecMatrix.Mode
  | .basic => .basic
  | _ => .fixed

def prepare (r : Row) (x : Instance) (m : Scenario) : Option (Objects.Value × World) := do
  match m with
  | .poison =>
    let (fn,h) := x.heap.allocate (proto functionPrototype)
    let (j,t) := h.allocate (RegExpLiveCursor.literal fn)
    let u ← put t x.id lastKey (.object j)
    return (.object j,u)
  | other =>
    let (none,h) ← setup x.id r.cursor.value x.heap other.setup | none
    return (r.value,h)

inductive Ready (r : Row) (x : Instance) : Scenario → Objects.Value → World → Prop where
  | basic : Prepared x.id r.cursor.value x.heap .basic none h → Ready r x .basic r.value h
  | fixed : Prepared x.id r.cursor.value x.heap .fixed none h → Ready r x .fixed r.value h
  | guarded : Prepared x.id r.cursor.value x.heap .fixed none h → Ready r x .guarded r.value h
  | poison : x.heap.allocate (proto functionPrototype) = (fn,h) →
      h.allocate (RegExpLiveCursor.literal fn) = (j,t) →
      h.node j = none → t.node j = some (RegExpLiveCursor.literal fn) →
      Set StringScripts.getter t x.id lastKey (.object j) (.object x.id) 3 (.normal true,u) →
      Ready r x .poison (.object j) u

theorem ready (ok : prepare r x m = some (v,u)) : Ready r x m v u := by
  cases m <;> rw [prepare] at ok
  case poison =>
    obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .poison rfl rfl
      ((x.heap.allocate (proto functionPrototype)).2.allocate_fresh (RegExpLiveCursor.literal x.heap.nodes.length))
      ((x.heap.allocate (proto functionPrototype)).2.node_allocate (RegExpLiveCursor.literal x.heap.nodes.length)) (written hit)
  all_goals try exact fun h => by cases h
  all_goals
    obtain ⟨⟨cb,t⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases cb with
    | some => cases done
    | none =>
      cases done
      first | exact .basic (prepared hit) | exact .fixed (prepared hit) | exact .guarded (prepared hit)

def branch (x : Instance) (h : World) : Scenario → Option (Bool × World)
  | .fixed => some (true,h)
  | .guarded => advances x h
  | _ => some (false,h)

inductive Branch (x : Instance) (h : World) : Scenario → Bool → World → Prop where
  | fixed : Branch x h .fixed true h
  | guarded : Advances x h b u → Branch x h .guarded b u
  | basic : Branch x h .basic false h
  | poison : Branch x h .poison false h

theorem taken (ok : branch x h m = some (b,u)) : Branch x h m b u := by
  cases m with
  | fixed => cases ok;exact .fixed
  | guarded => exact .guarded (advances_read ok)
  | basic => cases ok;exact .basic
  | poison => cases ok;exact .poison

end JsProof.Test262.RegExpDuckSearch
