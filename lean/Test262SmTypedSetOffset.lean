import Test262SmTypedSetRun

/-!
The offset check runs before source dispatch. The generic result applies even to an effectful offset expression and any typed-array target. The empty ArrayLiteral has its ordinary zero length. This property is never consulted by the transfer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSet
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



open TryCatch (World)
open TypedArrays
open TypedArrayStates (Layout)
open TypedArrays.Transfer (Context Phase Status)


def negative (x : Number) : Bool :=
  match ArraySearch.truncate x with
  | .negative _ | .negInfinity => true
  | _ => false

theorem range_iff (x : Number) (dst : Nat) :
    negative x = true ↔ Transfer.displacement dst (ArraySearch.truncate x) =
      .stop .negative .rangeError := by
  unfold negative
  cases ArraySearch.truncate x <;> simp [Transfer.displacement]

-- The result is independent of lookup on the source and the available
-- capacity *after* offset coercion. No hypothetical operation is needed.
theorem short {S : Type} {ctx : Context} {op : Transfer.Ops S} {h t : Heap S} {dst x}
    (typed : Transfer.typed op.has ctx.receiver = some dst)
    (done : op.toNumber h ctx.offset = some (.normal x,t)) (neg : negative x = true) :
    Transfer.Runs ctx op h .start ⟨.negative,.rangeError,t⟩ := by
  refine Transfer.offset_normal typed done ?_
  rw [(range_iff x dst).mp neg]
  exact .stop

def ordinary := Arrays.build (some 0) 0 []
def minimal : Memory := ⟨(HarnessSelf.initial.allocate ordinary).2.nodes,live .uint8 0,[]⟩
def zero := operations (config .uint8 0) []
def attempt (x : Number) : Context := ⟨target,.object 35,.primitive (.number x)⟩
def project (h : Memory) : World := {HarnessSelf.initial with nodes:=h.nodes}

structure Cut (x : Number) : Prop where
  allocation : Built .uint8 0
  source : minimal.node 35 = some ordinary
  length : Get zero.calls minimal 35 lengthKey (.object 35) 1 (.normal (num 0),minimal)
  negative : negative x = true
  order : Transfer.Runs (attempt x) zero minimal .start ⟨.negative,.rangeError,minimal⟩
  thrown : Checked .range (project minimal) (next .range (project minimal))

theorem cut_iff {x : Number} : negative x = true ↔ Cut x := by
  constructor
  · intro sign
    have live : Ready (project minimal) := fun _ _ old => Heap.allocate_preserves old ordinary
    exact ⟨built _ (by decide),rfl,get_iff.mpr rfl,sign,
      short (dst:=targetId) rfl rfl sign,live.checked _⟩
  · exact Cut.negative

theorem Cut.only {x out} (ok : Cut x) (ran : Transfer.Runs (attempt x) zero minimal .start out) :
    out.phase = .negative ∧ out.status = .rangeError ∧ out.heap.extra.events = [] := by
  rw [ran.unique ok.order]
  exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.SmTypedSet
