import Test262JSONRawWriteValue
import Test262JSONStringify

/-! Specialize the existing JSON serializer. All property reads,
key lists and array traversal use the ordinary operations. Unboxing
alone needs to distinguish a raw record from a container. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONRawWrite
open Objects
open Objects.JSONRaw (Registry State Grows frozen isRaw)
open Objects.Assign (bind_some_iff)
open Objects.Reviver (Through)
open GeneratorMeta (V)
open Values (Text checked_all)

def writer (start : State) : JSONWrite.Ops Registry :=
  {JSONWriteHeap.world ⟨start.nodes,()⟩ with unbox := Objects.JSONRaw.unbox}

def ops (start : State) : JSONSetup.Ops Registry where
  writer := writer start
  boxedKey _ _ := none
  boxedSpace _ _ := none

theorem no_hook {s : State} {i xs} (start : State) (node : s.node i = some (frozen xs)) :
    (writer start).getV s (.object i) JSONWrite.field = some (.normal .undef,s) := by
  change Objects.get JSONReviver.noGetters s i (.string JSONWrite.field)
    (.object i) s.nodes.length = _
  have room := Heap.node_lt node
  cases len : s.nodes.length with
  | zero => rw [len] at room;exact False.elim (Nat.not_lt_zero _ room)
  | succ n => rw [Objects.get,Objects.search,node]; rfl

theorem verbatim {s start : State} {i xs holder k fuel} {frame : JSONWrite.Frame}
    (filter : frame.settings.filter = JSONWrite.Filter.all)
    (hit : (writer start).getV s (.object holder) k = some (.normal (.object i),s))
    (slot : isRaw s (.object i) = true) (node : s.node i = some (frozen xs))
    (small : xs.length ≤ 9007199254740991) :
    JSONWrite.Trace (writer start) (fuel+1) frame s holder k (.normal (some xs),s) := by
  apply Objects.JSONRaw.verbatim small
  rw [filter,JSONWrite.Prepare]
  refine Through.normal hit ?_
  refine Through.normal (a := .object i) (h := s) ?_ ?_
  · rw [JSONWrite.Hook,ite_eq_left (by rfl)]
    exact Through.normal (no_hook start node) rfl
  · refine Through.normal (a := Objects.Value.object i) (h := s) ?_ ?_
    · rfl
    · exact Objects.JSONRaw.unboxes slot node

structure Assertion where
  expr : Expr
  expected : Text
  deriving Repr, Lean.ToExpr
abbrev Program := List Assertion

def invoke (expr : Expr) : Option (Outcome Registry (Option Text)) := do
  let (v,t) ← eval 32 JSONRaw.initial expr
  JSONSetup.run (ops t) 40 0 t v .undef .undef

def Called (expr : Expr) (out : Outcome Registry (Option Text)) :=
  ∃ v t, eval 32 JSONRaw.initial expr = some (v,t) ∧
    Grows JSONRaw.initial t ∧ JSONSetup.Run (ops t) 40 0 t v .undef .undef out

theorem called {expr out} (ok : invoke expr = some out) : Called expr out := by
  unfold invoke at ok
  obtain ⟨⟨v,t⟩,first,ran⟩ := bind_some_iff.mp ok
  exact ⟨v,t,first,grows 32 _ _ _ _ (Objects.JSONRaw.empty _) first,JSONSetup.run_iff.mp ran⟩

def good (a : Assertion) : Bool :=
  match invoke a.expr with
  | some (.normal (some xs),_) => decide (xs = a.expected)
  | _ => false

def Holds (a : Assertion) := ∃ t, Called a.expr (.normal (some a.expected),t)

theorem holds {a} (ok : good a = true) : Holds a := by
  unfold good at ok
  cases hit : invoke a.expr with
  | none => rw [hit] at ok;cases ok
  | some value =>
    obtain ⟨r,t⟩ := value
    rw [hit] at ok
    cases r with
    | normal x =>
      cases x with
      | none => cases ok
      | some value =>
        have same : value = a.expected := of_decide_eq_true ok
        rw [same] at hit
        exact ⟨t,called hit⟩
    | _ => cases ok

def check (p : Program) := p.all good
def Verified (p : Program) := ∀ a ∈ p, Holds a

theorem verified {p} (ok : check p = true) : Verified p :=
  fun _ atStep => holds ((checked_all good p).mp ok _ atStep)

end JsProof.Test262.JSONRawWrite
