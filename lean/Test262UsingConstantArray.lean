import Test262UsingConstantCell
import Test262ForOfArrayNext
import Test262ForOfProtocol
import Test262ArrayIteratorStart

/-!
The for-of in this profile is synchronous, including in an async callback. Its singleton literal and indexed read are projected separately from the freshly allocated iterator and its prototype chain. Neither the next index nor the element value participates in return lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingConstant
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option exponentiation.threshold 4096
open ForOf.Sparse (Pull realm)
def input := Arrays.build (some 1) 1 [some nullValue]
def ctx : ArrayIterator.Context := .bare

theorem singleton :
    ForOf.Sparse.Literal [some nullValue] input ∧
    Pull .direct input 0 (.value nullValue,realm input) ∧
    ForOf.Sparse.step .direct input 0 = some (.value nullValue,realm input) := by
  have read : ForOf.Sparse.Read input 0 (.normal nullValue,realm input) :=
    ForOf.Sparse.data rfl
  have pulled : Pull .direct input 0 (.value nullValue,realm input) :=
    .element (n := 1) (w := true) rfl (Nat.zero_lt_succ _) rfl read
  exact ⟨rfl,pulled,pulled.computes⟩

def missing : Prop :=
  Get StringScripts.getter ctx.heap ctx.iterator.1 (key "return") (.object ctx.iterator.1)
    4 (.normal .undef,ctx.heap)

theorem absent : missing := get_iff.mpr rfl

/-- A normal completion or pending throw passes through an absent
return unchanged. Keep the call branch universally quantified. -/
def cleanup {S : Type} (call : S → ForOf.ReturnResult × S) : ForOf.Cleanup S :=
  ⟨fun s => (.absent,s),call⟩

theorem no_return {S : Type} (call : S → ForOf.ReturnResult × S) (s : S)
    (pending : ForOf.Exit) : (cleanup call).close pending s = (pending,s) :=
  ForOf.absent _ rfl

def Close (b : Bool) {S : Type} (s : S) : Prop :=
  b = true → missing ∧
    ∀ call, (cleanup call).close (.raised .typeError) s = (.raised .typeError,s)

theorem closed (b : Bool) {S : Type} (s : S) : Close b s :=
  fun _ => ⟨absent,fun _ => no_return ..⟩

end JsProof.Test262.UsingConstant
