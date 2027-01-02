import FlowVariableHoistLayout
import Test262VariableGlobal

/-!
Identifier and computed property references are resolved separately.
Two successive if statements perform the second lookup only if the
first comparison succeeds. The bitwise guard always evaluates both
operands, in source order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.VariableGlobalComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key Heap)
open Values (Text)
open GeneratorMeta (V key ascii num flag)
open FunctionResolutionComposition (fill fill_eq self self_eq write write_eq read_eq erase erase_eq)
open VariableGlobal (Reference Mode world global literal cursor marker attributes)
variable {p : VariableGlobal.Program} {mode : Mode} {g t : Object} {x : String}
  {h u : Heap Unit} {v : V} {name prop : Text}

def compareAt (r : Reference) (expected : V) : Code Object Bool :=
  (FunctionResolutionComposition.read r).bind fun v => .done (GeneratorMeta.strict v expected)

theorem compared {r expected} :
    Trace (compareAt r expected) g true t ↔ VariableGlobal.Compare g r expected ∧ g = t := by
  rw [Trace,trace_iff,compareAt,sequence,read_eq,VariableGlobal.Compare]
  cases VariableGlobal.value g r with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨⟨_,bad,_⟩,_⟩; cases bad
  | some a =>
    change some (GeneratorMeta.strict a expected,g) = some (true,t) ↔ _
    rw [Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨ok,rfl⟩;exact ⟨⟨a,rfl,ok⟩,rfl⟩
    · rintro ⟨⟨b,eq,ok⟩,rfl⟩; cases eq;exact ⟨ok,rfl⟩

def field (x : String) : Reference := .field (ascii x)

theorem field_eq (x actual expected) :
    effect (compareAt (field x) expected) (VariableGlobal.store x actual) =
      some (GeneratorMeta.strict actual expected,VariableGlobal.store x actual) ∧
    effect (compareAt (.name x) expected) (VariableGlobal.store x actual) =
      some (GeneratorMeta.strict actual expected,VariableGlobal.store x actual) := by
  have h := (VariableGlobal.reads x actual).1
  have yes : effect (compareAt (.name x) expected) (VariableGlobal.store x actual) =
      some (GeneratorMeta.strict actual expected,VariableGlobal.store x actual) := by
    rw [compareAt,sequence,read_eq,h]; rfl
  exact ⟨yes,yes⟩

def paired (x : String) (prop name : Text) : Code Object Unit :=
  (compareAt (field x) (literal prop)).bind fun left =>
    insist left <| (compareAt (.name x) (literal name)).bind fun right =>
    insist right (.done ())

def bitwise (x : String) (name prop : Text) : Code Object Unit :=
  (compareAt (.name x) (literal name)).bind fun left =>
    (compareAt (field x) (literal prop)).bind fun right =>
    insist (!(!left || !right)) (.done ())

theorem paired_eq (x v prop name) :
    store (paired x prop name) (VariableGlobal.store x (literal v)) =
      if VariableGlobal.agrees v prop name then some (VariableGlobal.store x (literal v)) else none := by
  rw [paired,store_bind,(field_eq ..).1,VariableGlobal.agrees]
  cases GeneratorMeta.strict (literal v) (literal prop)
  · rfl
  · dsimp only [Bind.bind,Option.bind,insist,ite_true]
    rw [ite_eq_left rfl,store_bind,(field_eq ..).2]
    cases GeneratorMeta.strict (literal v) (literal name) <;> rfl

theorem bitwise_eq (x v name prop) :
    store (bitwise x name prop) (VariableGlobal.store x (literal v)) =
      if VariableGlobal.agrees v prop name then some (VariableGlobal.store x (literal v)) else none := by
  rw [bitwise,store_bind,(field_eq ..).2,VariableGlobal.agrees]
  dsimp only [Bind.bind,Option.bind]
  rw [store_bind,(field_eq ..).1]
  cases GeneratorMeta.strict (literal v) (literal prop) <;>
    cases GeneratorMeta.strict (literal v) (literal name) <;> rfl

end JsProof.Test262.VariableGlobalComposition
