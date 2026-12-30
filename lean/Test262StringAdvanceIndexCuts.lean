import Test262StringAdvanceIndex

/-! Check each heap and flag snapshot against the standard String protocol realm. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
namespace JsProof.Test262.StringAdvanceIndex
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpTemplate (text)
open RegExpCore (Code Pattern)
open RegExpProtocol (Instance)
open StringProtocolOverride (protocol site)
open StringNormalArgument (method found)
open Objects.Strings
open RegExpSetSite (Literal Entered createRx entered)

structure Ticket where
  nodes : List Objects.Object
  slots : List (ObjectId × Text)
  deriving Lean.ToExpr

def root : Ticket := ⟨[],[]⟩

def snapshot (r : Realm) : Ticket :=
  ⟨r.heap.nodes.drop initial.heap.nodes.length,r.scope.slots⟩

def restart (x : Ticket) : Realm :=
  let h := initial.heap
  ⟨{h with nodes := h.nodes ++ x.nodes},{slots := x.slots}⟩

def result (x : Ticket) := some (restart x)
def passed (x : Ticket) (qs : Program) := (walk (restart x) qs).isSome
def part (x : Ticket) (qs : Program) := walk (restart x) qs
def join (xs ys : Program) := xs ++ ys

theorem append_walk (a b : Program) {r t : Realm} (first : walk r a = some t) :
    walk r (a ++ b) = walk t b := by
  induction a generalizing r with
  | nil => cases first;rfl
  | cons q qs ih =>
    obtain ⟨u,one,others⟩ := Assign.bind_some_iff.mp first
    rw [List.cons_append,walk,one]
    exact ih others

theorem merge (a b : Program) (x y : Ticket) (first : part x a = result y)
    (rest : passed y b = true) : passed x (a ++ b) = true := by
  unfold passed
  rw [append_walk a b (t := restart y) first]
  exact rest

theorem end_ok (x : Ticket) : passed x [] = true := rfl

theorem begin_ok (p : Program) (ok : passed root p = true) : check p = true := ok

end JsProof.Test262.StringAdvanceIndex
