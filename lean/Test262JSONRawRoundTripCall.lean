import Test262JSONRawWrite
import Test262JSONSlice
import Test262BigIntConversionCast
import Test262CompoundNumbers
import Test262BinaryBig
import Test262NumberSurfaceConstants

/-! Compute an exact BigInt sum. JSON.parse's reviver destructures
the third argument. It checks the actual remainder of the rounded
Number, then parses the original digit string as an exact BigInt. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JSONRawRoundTrip
open Objects
open Values (Text Number Datum)
open Objects.Assign (bind_some_iff)
open GeneratorMeta (V Store)

def base := NumberSurface.Constant.maxSafe.value

def exact (delta : Int) : Option Int := do
  let .value n ← BigIntConversion.invoke (.primitive (.number base)) | none
  let .ok z ← BinaryScript.Big.run .add n delta | none
  return z

theorem exact_sum {delta z} (ok : exact delta = some z) :
    BigIntConversion.Called (.primitive (.number base)) (.value 9007199254740991) ∧
      z = 9007199254740991 + delta := by
  have initial : BigIntConversion.invoke (.primitive (.number base)) =
      some (.value 9007199254740991) := by rfl
  rw [exact,initial] at ok
  exact ⟨BigIntConversion.called_iff.mp initial,(Option.some.inj ok).symm⟩

def restore (xs : Text) : V → Option V
  | .primitive (.number n) => do
    let rem ← Compound.ArithmeticNumber.remainder n (Number.ofNat 1)
    if rem.strictEqual (Number.ofNat 0) then
      let .value z ← BigIntConversion.invoke (.primitive (.text xs)) | none
      return .primitive (.big z)
    else return .primitive (.number n)
  | x => some x

theorem restored {xs n z} (ok : restore xs (.primitive (.number n)) = some (.primitive (.big z))) :
    (∃ rem, Compound.ArithmeticNumber.remainder n (Number.ofNat 1) = some rem ∧
      rem.strictEqual (Number.ofNat 0) = true) ∧
    BigIntConversion.Called (.primitive (.text xs)) (.value z) := by
  rw [restore] at ok
  obtain ⟨r,computed,ok⟩ := bind_some_iff.mp ok
  split at ok
  next test =>
    obtain ⟨result,cast,last⟩ := bind_some_iff.mp ok
    cases result <;> cases last
    exact ⟨⟨_,computed,test⟩,BigIntConversion.called_iff.mp cast⟩
  next => cases ok

def visit (s : Store) (v : V) : Option Reviver.Context → Option (Outcome Unit V)
  | none => none
  | some ctx => do
    let (i,t) := s.allocate (ctx.image 0)
    let (.normal (.primitive (.text xs)),u) ←
      Objects.get JSONReviver.noGetters t i Reviver.sourceKey (.object i) 1 | none
    return (.normal (← restore xs v),u)

def world : Reviver.Ops Unit :=
  {JSONReviver.ordinary ModuleJSON.Data.initial JSONReviver.noGetters
    (fun _ _ _ _ => none) with call := fun s _ _ v ctx => visit s v ctx}

def contextHeap (s : Store) (xs : Text) :=
  (s.allocate (Reviver.Context.image ⟨some xs⟩ 0)).2

theorem lookup_source (s : Store) (xs : Text) :
    Get JSONReviver.noGetters (contextHeap s xs) s.nodes.length Reviver.sourceKey
      (.object s.nodes.length) 1 (.normal (.primitive (.text xs)),contextHeap s xs) :=
  ⟨_,.own (Heap.node_allocate s _) (Object.own_put _ _ _),.data⟩

theorem visit_source (s : Store) (xs : Text) (v : V) :
    visit s v (some ⟨some xs⟩) =
      (restore xs v).map (fun w => (.normal w,contextHeap s xs)) := by
  rw [visit]
  change (Objects.get JSONReviver.noGetters (contextHeap s xs) s.nodes.length Reviver.sourceKey
    (.object s.nodes.length) 1).bind _ = _
  rw [Objects.get_iff.mp (lookup_source s xs)]
  dsimp only [Option.bind,Bind.bind]
  cases restore xs v <;> rfl

end JsProof.Test262.JSONRawRoundTrip
