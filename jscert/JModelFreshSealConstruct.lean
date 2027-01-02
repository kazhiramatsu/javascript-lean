import FlowDataViewNewInstall
import Test262FreshSealAllocation

/-! The parsed operand determines one slot payload. A DataView
also has its allocation and second capacity check on the VM. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.SealedFresh
open Test262.FreshSeal
open Test262

def product : Invocation → Product
  | .noArgs brand => .ordinary (.ready brand)
  | .aggregateEmpty => .ordinary (.aggregate [])
  | .regexpEmpty => .ordinary (.regexp 0)
  | .buffer shared size => .ordinary (.bytes shared size)
  | .dataView n => .ordinary (.view n)
  | .typed e => .indexed e
  | .emptyProxy => .forward
  | .weakRefObject => .ordinary (.weakRef true)
  | .registryEmptyCleanup => .ordinary (.registry 0)
  | .promiseEmptyExecutor => .ordinary (.pending 1)
  | .compiled via => .ordinary (.dynamic via.inherited)

def Initializes (n : Nat) := DataViewFlow.Trace
    (DataViewCreation.initializeView (installed n) (.done (.ok 0)) none (.done (.ok ⟨2,0⟩)))
    () (.ok ⟨⟨2,0⟩,⟨1,0,some n⟩⟩) ()

theorem initializes (n : Nat) : Initializes n ↔ WholeView n :=
  DataViewCreation.constructs (input:=installed n) (fun _ => rfl)
    .absent (allocate:=fun u => (.ok ⟨2,0⟩,u)) (fun _ => rfl)

def Authorized (dynamicProfile : Bool) : Invocation → Prop
  | .compiled _ => dynamicProfile = true
  | .buffer _ size => size ≤ 4096
  | .dataView size => size ≤ 4096 ∧ Initializes size
  | _ => True

theorem creates {dynamicProfile : Bool} {c : Invocation} {p : Product} :
    Creates dynamicProfile c p ↔ Authorized dynamicProfile c ∧ p = product c := by
  constructor
  · intro created
    cases created with
    | compile yes => exact ⟨yes,rfl⟩
    | bytes bound => exact ⟨bound,rfl⟩
    | view bound made => exact ⟨⟨bound,(initializes _).mpr made⟩,rfl⟩
    | _ => exact ⟨True.intro,rfl⟩
  · rintro ⟨allowed,rfl⟩
    cases c with
    | noArgs => exact .withoutArguments
    | aggregateEmpty => exact .aggregate
    | regexpEmpty => exact .regexp
    | buffer => exact .bytes allowed
    | dataView n => exact .view allowed.1 ((initializes n).mp allowed.2)
    | typed => exact .empty
    | emptyProxy => exact .proxy
    | weakRefObject => exact .weak
    | registryEmptyCleanup => exact .cleanup
    | promiseEmptyExecutor => exact .pending
    | compiled => exact .compile allowed

end JsProof.JSCert.Registered.SealedFresh
