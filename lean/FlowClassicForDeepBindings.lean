import FlowAnnexEvalCells
import Test262ClassicForDeepBindings

/-!
A self-assignment resolves and reads the old value before writing.
Only a sloppy initial write can materialize a missing binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForDeepComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)

open ForOf (Scalar)
open ClassicForDeep (Cell initial Layout Mode probed hoisted)
variable {l : Layout} {strict : Bool} {s t : Cell} {v : Scalar}

def put (strict : Bool) (v : Scalar) : Code Cell Unit :=
  .read fun
    | .own flag _ => .write (.own flag v) (.done ())
    | .missing => if strict then .blocked "strict unresolvable assignment"
                  else .write (.own true v) (.done ())

def assignSelf (strict : Bool) : Code Cell Unit :=
  .read fun
    | .missing => .blocked "unresolvable reference"
    | .own _ old => put strict old

theorem put_eq (strict v s) : store (put strict v) s = Cell.put strict v s := by
  cases s <;> cases strict <;> rfl

theorem self_eq (strict s) : store (assignSelf strict) s = Cell.self strict s := by
  cases s <;> rfl

theorem put_iff : Trace (put strict v) s () t ↔ Cell.put strict v s = some t := by
  rw [Trace,store_trace,put_eq]

theorem self_iff : Trace (assignSelf strict) s () t ↔ Cell.self strict s = some t := by
  rw [Trace,store_trace,self_eq]

structure BoundNames (l : Layout) (strict : Bool) : Prop where
  allowed : l.permitted strict = true
  probes : ∀ n, probed l n = true → Trace (assignSelf strict) (initial l n) () (.own false .undef)
  first : ∀ n, n.admitted → ∀ v, Trace (put strict v) (initial l n) () (.own (!hoisted l n) v)
  next : ∀ flag old v, Trace (put strict v) (.own flag old) () (.own flag v)

theorem names_iff : BoundNames l strict ↔ ClassicForDeep.BoundNames l strict :=
  ⟨fun x => ⟨x.allowed,fun n h => self_iff.mp (x.probes n h),fun n h v => put_iff.mp (x.first n h v),
    fun flag old v => put_iff.mp (x.next flag old v)⟩,
   fun x => ⟨x.allowed,fun n h => self_iff.mpr (x.probes n h),fun n h v => put_iff.mpr (x.first n h v),
    fun flag old v => put_iff.mpr (x.next flag old v)⟩⟩

theorem strict_missing (mixed : Bool) :
    ¬Trace (put true (.text [])) (initial ⟨.sloppy,mixed⟩ .out) () t := by
  rw [put_iff,ClassicForDeep.strict_rejects_implicit]
  intro h; cases h

end JsProof.Test262.ClassicForDeepComposition
