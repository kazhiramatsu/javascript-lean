import Test262SyncEvalParamsStore

/-!
Saved links remain live under later mutation. A lexical or var declaration in the body can affect the current lookup without affecting the earlier closure, even for an arbitrary replacement value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.SyncEvalParams
def Binding.shadows (binding : Binding) (outer : Cell) : Cell :=
  match binding with
  | .absent => outer
  | .function => .function
  | .variable v | .lexical v => .text v

theorem Store.invoke_stable (s : Store) (chain : s.saved = some argumentsChain)
    (vars lex : Option Cell) :
    ({s with variables := vars, lexical := lex} : Store).invoke = s.invoke := by
  cases s with
  | mk g c p v l saved =>
    change saved = some argumentsChain at chain
    cases chain
    rfl

theorem Store.captured (s : Store) {v : Cell}
    (param : s.parameters = none) (present : s.caller = some v)
    (chain : s.saved = some argumentsChain) :
    s.invoke = some v ∧ Found s argumentsChain v := by
  have proof : Found s argumentsChain v := .parent param (.here present)
  rw [invoke,chain]
  exact ⟨found_iff.mpr proof,proof⟩

theorem Store.late_value (s : Store) (param : s.parameters = none)
    (chain : s.saved = some argumentsChain) (v : Cell) :
    ({s with caller := some v} : Store).invoke = some v :=
  (Store.captured {s with caller := some v} param rfl chain).1

def scope (g : Global) (v : Cell) (save : Bool) : Store :=
  {global := g, caller := some v, saved := if save then some argumentsChain else none}

theorem body_lookup (g : Global) (v : Cell) (save : Bool) (b : Binding) :
    ((scope g v save).enter b).read bodyChain = some (b.shadows v) ∧
    ((scope g v save).enter b).invoke = (if save then some v else none) ∧
    ((scope g v save).enter b).global = g := by
  cases b <;> cases save <;> exact ⟨rfl,rfl,rfl⟩

theorem simultaneous (g : Global) (v : Cell) (b : Binding) :
    let after := (scope g v true).enter b
    Found after bodyChain (b.shadows v) ∧ Found after argumentsChain v := by
  have right := (body_lookup g v true b).2.1
  refine ⟨found_iff.mp (body_lookup g v true b).1,found_iff.mp ?_⟩
  cases b <;> exact right

theorem lexical_shadow (s : Store) (v : Text) :
    (s.enter (.lexical v)).read bodyChain = some (.text v) := rfl

theorem enter_preserves (s : Store) (b : Binding) :
    (s.enter b).global = s.global ∧
    (s.enter b).read argumentsChain = s.read argumentsChain ∧
    (s.enter b).saved = s.saved := by
  cases b <;> exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.SyncEvalParams
