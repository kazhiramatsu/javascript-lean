import ObjectDataViewAllocation
import ObjectFreshSealIndexed
import ObjectFreshSealForward

/-! Constructor signatures for a single fresh Object.seal operand.
Only empty iterables, fresh objects, empty functions and small fixed
buffers are allowed. No conversion can invoke user-defined code.
Shapes carry the intrinsic identity and the observable initialization
facts used at this boundary. The seal theorem below is parametric in
all remaining slots and ordinary own descriptors. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FreshSeal
open Objects
open Objects.TypedArrays (Element)
open Objects.DataViews.Construction (Input Constructs)

inductive Empty where
  | map | set | weakMap | weakSet | error | evalError | rangeError
  | referenceError | syntaxError | typeError | uriError
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Sample where
  | function | arrow | asyncFunction | asyncArrow | generator | asyncGenerator
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Dynamic where
  | normal | asyncFunction | generator | asyncGenerator
  deriving Repr, Lean.ToExpr, DecidableEq

-- The constructor inherited from the prototype of a syntactic arrow
-- is Function or AsyncFunction. The arrow itself is not constructed.
def Sample.inherited : Sample → Dynamic
  | .function | .arrow => .normal
  | .asyncFunction | .asyncArrow => .asyncFunction
  | .generator => .generator
  | .asyncGenerator => .asyncGenerator

inductive Invocation where
  | noArgs (brand : Empty)
  | aggregateEmpty | regexpEmpty
  | buffer (shared : Bool) (n : Nat)
  | dataView (n : Nat)
  | typed (e : Element)
  | emptyProxy
  | weakRefObject
  | registryEmptyCleanup
  | promiseEmptyExecutor
  | compiled (via : Sample)
  deriving Repr, Lean.ToExpr, DecidableEq

inductive State where
  | ready (brand : Empty)
  | aggregate (errors : List Value) | regexp (lastIndex : Nat)
  | bytes (shared : Bool) (n : Nat)
  | view (n : Nat)
  | weakRef (kept : Bool)
  | registry (registered : Nat)
  | pending (executorCalls : Nat)
  | dynamic (kind : Dynamic)
  deriving Repr, Lean.ToExpr

inductive Product where
  | ordinary (state : State)
  | indexed (e : Element)
  | forward
  deriving Repr, Lean.ToExpr

def Invocation.code : Invocation → Bool
  | .compiled _ => true
  | _ => false

def Invocation.small : Invocation → Bool
  | .buffer _ n | .dataView n => decide (n ≤ 4096)
  | _ => true

def installed (n : Nat) : Input Unit where
  newTarget := true
  buffer := some 1
  fixed := true
  offset := fun u => (.ok 0,u)
  count := none
  observe := fun _ _ => .live n

def WholeView (n : Nat) :=
  Constructs (installed n) (fun u => (.ok ⟨2,0⟩,u)) () (.ok ⟨⟨2,0⟩,⟨1,0,some n⟩⟩,())

theorem constructed_view (n : Nat) : WholeView n := by
  let plan : DataViews.Construction.Candidate := ⟨⟨1,0,some n⟩,n,false⟩
  refine Constructs.allocated (p := plan) (a := ⟨2,0⟩) (t := ()) ?_ rfl ?_
  · apply DataViews.Construction.begins_iff.mp
    change (if 0 ≤ n then DataViews.Construction.extent (installed n) 1 0 n ()
      else (.error .initialOffset,())) = _
    rw [ite_eq_left (Nat.zero_le n)]
    rfl
  · exact .ready (Nat.zero_le n)

inductive Creates (permission : Bool) : Invocation → Product → Prop where
  | withoutArguments : Creates permission (.noArgs c) (.ordinary (.ready c))
  | aggregate : Creates permission .aggregateEmpty (.ordinary (.aggregate []))
  | regexp : Creates permission .regexpEmpty (.ordinary (.regexp 0))
  | bytes : n ≤ 4096 → Creates permission (.buffer shared n) (.ordinary (.bytes shared n))
  | view : n ≤ 4096 → WholeView n → Creates permission (.dataView n) (.ordinary (.view n))
  | empty : Creates permission (.typed e) (.indexed e)
  | proxy : Creates permission .emptyProxy .forward
  | weak : Creates permission .weakRefObject (.ordinary (.weakRef true))
  | cleanup : Creates permission .registryEmptyCleanup (.ordinary (.registry 0))
  | pending : Creates permission .promiseEmptyExecutor (.ordinary (.pending 1))
  | compile : permission = true →
      Creates permission (.compiled s) (.ordinary (.dynamic s.inherited))

theorem creates_iff {allow : Bool} {call : Invocation} :
    (∃ p, Creates allow call p) ↔ call.small = true ∧ (call.code = true → allow = true) := by
  constructor
  · rintro ⟨p,run⟩
    cases run with
    | bytes size | view size _ => exact ⟨decide_eq_true size,fun bad => by cases bad⟩
    | compile ok => exact ⟨rfl,fun _ => ok⟩
    | _ => exact ⟨rfl,fun bad => by cases bad⟩
  · rintro ⟨size,permission⟩
    cases call with
    | noArgs => exact ⟨_,.withoutArguments⟩
    | aggregateEmpty => exact ⟨_,.aggregate⟩
    | regexpEmpty => exact ⟨_,.regexp⟩
    | buffer => exact ⟨_,.bytes (of_decide_eq_true size)⟩
    | dataView => exact ⟨_,.view (of_decide_eq_true size) (constructed_view _)⟩
    | typed => exact ⟨_,.empty⟩
    | emptyProxy => exact ⟨_,.proxy⟩
    | weakRefObject => exact ⟨_,.weak⟩
    | registryEmptyCleanup => exact ⟨_,.cleanup⟩
    | promiseEmptyExecutor => exact ⟨_,.pending⟩
    | compiled => exact ⟨_,.compile (permission rfl)⟩

theorem blocked_compile (s : Sample) (p : Product) : ¬ Creates false (.compiled s) p := by
  intro run
  cases run with
  | compile bad => cases bad

end JsProof.Test262.FreshSeal
