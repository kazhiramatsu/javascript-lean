import Test262AsyncWithMaskHeap

/-!
Desugaring of the two admitted function bodies. In one function var v is hoisted and already bound to undefined at the first with. With two immediately invoked functions, only the second creates that binding. The two reads after the second invocation occur in the outer function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncWithMask
open GeneratorMeta (V num)
open JsProof.Objects.Compound.Env (Record)

/-- Every admitted lookup is a plain data read. An explicit global
property read never consults the unscopables symbol. -/
def flow (nested : Bool) (x y : V) (input : Store) :
    Option (Store × List V) := do
  let h := withLocal input (if nested then none else some .undef)
  let h ← bump false h
  let h ← bump true h
  let (_,first,h) ← lookup true h
  let h := if nested then withLocal h (some .undef) else h
  let h ← bump false h
  let (_,h) ← put false x h
  let h ← bump true h
  let (_,mid,h) ← lookup true h
  let (_,h) ← put true y h
  let (_,after,h) ← lookup false h
  let g ← direct h
  let seen := [first,mid,after,g]
  let outside := withLocal h input.extra.localV
  if nested then
    let (_,outer,h) ← lookup false outside
    let original ← direct h
    pure (h,seen ++ [outer,original])
  else pure (outside,seen)

def observations (nested : Bool) (global x y : V) : List V :=
  if nested then [global,x,y,global,global,global] else [.undef,x,y,global]

theorem masked (nested : Bool) (g x y : V) (n : Nat) :
    flow nested x y (heap true g none n) =
      some (heap true g none (n+4),observations nested g x y) := by
  cases nested <;> rfl

theorem no_escape (nested : Bool) (g x y : V) (n : Nat) {final observed}
    (h : flow nested x y (heap true g none n) = some (final,observed)) :
    final.nodes = (heap true g none n).nodes ∧ final.extra.localV = none ∧
      final.extra.count = n+4 ∧ direct final = some g ∧
      observed = observations nested g x y := by
  rw [masked] at h
  cases h
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- An unblocked read at the same point selects the global object even
if the lexical variable was initialized. These two references differ
regardless of whether the stored values happen to be equal. -/
theorem owner_changes (g x : V) (n : Nat) :
    (lookup true (heap true g (some x) n)).map Prod.fst = some (Record.frame 0) ∧
    (lookup true (heap false g (some x) n)).map Prod.fst = some (.object 0 true) :=
  ⟨rfl,rfl⟩

def scriptBody (nested : Bool) (g x y : V) (previous : Nat) :
    Option (Store × List V) := do
  let outer ← bump false (heap true g none previous)
  let (h,seen) ← flow nested x y outer
  let last ← bump false h
  return (last,seen)

theorem six_increments (nested : Bool) (g x y : V) (previous : Nat) :
    scriptBody nested g x y previous =
      some (heap true g none (previous+6),observations nested g x y) := by
  cases nested <;> rfl

end JsProof.Test262.AsyncWithMask
