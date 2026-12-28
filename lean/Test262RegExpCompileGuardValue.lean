import Test262RegExpCompileGuardSite

/-! A zero-argument assertion thunk has no mapped indices in either
mode. Only object identity and absence of a RegExp slot are observable.
The projection omits callee, iterator and callback identities. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileGuard
open Objects
open RegExpRecompile (Machine)
open RegExpIterator (globalId)
open RegExpMatch (Lookup)
open PrimitiveHome (key)

inductive Fresh where
  | ordinary | array | arguments
  deriving Lean.ToExpr

inductive Input where
  | primitive (v : Values.Datum)
  | symbol (name : String)
  | fresh (kind : Fresh)
  deriving Lean.ToExpr

def Fresh.visible : Fresh → Object
  | .ordinary => StringScripts.proto 0
  | .array => Arrays.build (some 1) 0 []
  | .arguments => Arguments.visible 0 []

theorem array_empty : Arrays.literal (some 1) [] = some Fresh.array.visible := rfl

theorem no_aliases (strict : Bool) :
    (if strict then [] else ArgumentScripts.aliases 0 [] []) = [] ∧
    Fresh.arguments.visible.own Assign.lengthKey = some (Arguments.size 0) := by
  cases strict <;> exact ⟨rfl,Arguments.initial_length _ []⟩

def symbolRef (name : String) : Lookup := ⟨globalId,key name,.symbol localId⟩

def operand (m : Machine) : Input → Option (Objects.Value × Machine)
  | .primitive v => some (.primitive v,m)
  | .symbol x => if (symbolRef x).check m.heap then some (.symbol localId,m) else none
  | .fresh a =>
    let (i,h) := m.heap.allocate a.visible
    if (m.slots i).isNone then some (.object i,{m with heap := h}) else none

inductive Operand (m : Machine) : Input → Objects.Value → Machine → Prop where
  | primitive : Operand m (.primitive x) (.primitive x) m
  | symbol : (symbolRef x).Read m.heap → Operand m (.symbol x) (.symbol localId) m
  | fresh : m.heap.allocate a.visible = (i,h) → m.heap.node i = none →
      m.slots i = none → Operand m (.fresh a) (.object i) {m with heap := h}

theorem evaluated (ok : operand m x = some (v,t)) : Operand m x v t := by
  cases x with
  | primitive => cases ok;exact .primitive
  | symbol =>
    rw [operand] at ok
    split at ok
    next seen => cases ok;exact .symbol (Lookup.read seen)
    next => cases ok
  | fresh a =>
    rw [operand] at ok
    dsimp only at ok
    split at ok
    next free =>
      cases ok
      refine .fresh rfl (m.heap.allocate_fresh a.visible) ?_
      cases e : m.slots (m.heap.allocate a.visible).1 with
      | none => rfl
      | some => rw [e] at free;cases free
    next => cases ok

theorem Operand.unbranded {m t : Machine} (h : Operand m x v t) :
    Objects.RegExpRecompile.require t v = none := by
  cases h with
  | primitive | symbol => rfl
  | fresh _ _ slot => rw [Objects.RegExpRecompile.require];dsimp only;rw [slot];rfl

theorem Operand.preserves {m t : Machine} (h : Operand m x v t) :
    t.slots = m.slots ∧
      ∀ j o, m.heap.node j = some o → t.heap.node j = some o := by
  cases h with
  | primitive | symbol => exact ⟨rfl,fun _ _ e => e⟩
  | fresh alloc _ _ =>
    refine ⟨rfl,fun j o hit => ?_⟩
    cases alloc
    exact Heap.allocate_preserves hit _

end JsProof.Test262.RegExpCompileGuard
