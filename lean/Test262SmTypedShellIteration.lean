import Test262SmTypedShellRoster

/-!
Closed helper-side reads are paid once. Zip each real next() result against the consuming body. The original frozen arrays cannot be reached from the private effect projections of these bodies.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedShell
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)

set_option maxHeartbeats 3500000

theorem native : Read .native := exact_order rfl
theorem wrappers : Read .wrappers := exact_order rfl
theorem combined : Read .any := exact_order rfl

theorem roster_read (g : Group) : Read g := by
  cases g with
  | native => exact native
  | wrappers => exact wrappers
  | any => exact combined

def Loop {S : Type} (g : Group) (step : Ctor → S → S → Prop) (s t : S) :=
  ∃ last, SmSuperSpread.Spread (source g) arrayId (roster g).length
    ((roster g).map Ctor.value) last ∧
    SmTypedLoop.Loop Ctor.value step (SmSuperSpread.start (source g) arrayId) (roster g) s last t

theorem loop_iff {S : Type} {step : Ctor → S → S → Prop} {g s t} :
    Loop g step s t ↔ Visits step (roster g) s t := by
  constructor
  · rintro ⟨_,_,ok⟩
    exact (SmTypedLoop.unzip ok).2
  · intro steps
    obtain ⟨z,got⟩ := roster_read g
    exact ⟨z,got,SmTypedLoop.zip got.steps steps⟩

theorem Loop.each {S : Type} {step : Ctor → S → S → Prop} {g s t c}
    (ok : Loop g step s t) (hit : c ∈ roster g) : ∃ a b, step c a b := by
  have visits := loop_iff.mp ok
  clear ok
  generalize roster g = xs at visits hit
  induction visits with
  | done => cases hit
  | more head _ ih =>
    rcases List.mem_cons.mp hit with rfl|next
    · exact ⟨_,_,head⟩
    · exact ih next

theorem Loop.count {step : Ctor → World → World → Prop} {g h t f}
    (ok : Loop g step h t)
    (each : ∀ c a b, step c a b → b.nodes.length = a.nodes.length + f) :
    t.nodes.length = h.nodes.length + (roster g).length * f := by
  have visits := loop_iff.mp ok
  clear ok
  generalize roster g = xs at visits ⊢
  induction visits with
  | done => rw [List.length_nil,Nat.zero_mul,Nat.add_zero]
  | more head _ ih =>
    rw [ih,each _ _ _ head,List.length_cons,Nat.succ_mul,Nat.add_assoc, Nat.add_comm f]

end JsProof.Test262.SmTypedShell
