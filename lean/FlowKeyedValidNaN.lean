import FlowKeyedValidRound
import FlowLinearQueryChecks
import FlowLinearOptional
import Test262KeyedValidNaNRead

/-!
Nine arithmetic inputs, their index checks, and the collection method
trace are separate executable components. A Map replaces its prior
entry and a Set retains its member on each repeated NaN insertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedValidComposition
open Values Objects Flow.Linear
open Keyed (Table Registered)
open Keyed.RoundTrip (Action)
open KeyedGate (Trace)
variable {reg : Registered} {id : ObjectId} {kind : Keyed.Kind}
  {xs ys : Table} {q : Action} {qs more : List Action}
open KeyedValid
open KeyedValid.NanInputs (Container)
open Keyed.RoundTrip (visits before)
variable {c : Container} {ns : List Number} {strict : Bool}


def numbers : Query.Op (List Number) :=
  let z := Number.posZero
  fetch (Compound.BinaryArithmetic.product .nan z) fun product =>
  fetch (Compound.BinaryArithmetic.quotient z z) fun zeroRatio =>
  fetch (Compound.BinaryArithmetic.quotient .posInfinity .posInfinity) fun infRatio =>
  fetch (Decimal.ofRatio false 1 2) fun half =>
  fetch (NumberExponent.run (Number.ofNat 1).negate half) fun root =>
  fetch (NumericText.toNumber (GeneratorMeta.ascii "Not-a-Number")) fun text =>
    .done [.nan,.nan,product,zeroRatio,infRatio,zeroRatio.negate,root,root.negate,text]

theorem numbers_eq : Query.eval numbers = NanInputs.inputs := by
  rw [numbers,NanInputs.inputs]
  dsimp only
  rw [Query.lookup]
  apply continue_eq;intro _
  rw [Query.lookup]
  apply continue_eq;intro _
  rw [Query.lookup]
  apply continue_eq;intro _
  rw [Query.lookup]
  apply continue_eq;intro _
  rw [Query.lookup]
  apply continue_eq;intro _
  rw [Query.lookup];rfl

def index (i : Nat) : Query.Op Unit :=
  let n := Number.ofNat i
  insist (decide (Number.posZero.lt n = decide (0 < i))) <|
    match i with
    | 0 => .done ()
    | j+1 => insist (decide (Compound.BinaryArithmetic.sum n (Number.ofNat 1).negate =
        some (Number.ofNat j))) (.done ())

theorem index_iff (i : Nat) :
    Query.eval (index i) = some () ↔ NanInputs.arithmetic i = true := by
  unfold index NanInputs.arithmetic
  rw [Query.require_iff,Bool.and_eq_true_iff]
  apply and_congr_right;intro _
  cases i with
  | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ =>
    dsimp only
    rw [Query.require_iff]
    exact ⟨And.left,fun ok => ⟨ok,rfl⟩⟩

def inputs : Query.Op (List Number) :=
  numbers.bind fun ns =>
  Flow.Linear.require (ns = List.replicate ns.length Number.nan) <|
  (Flow.Series.compile index (List.range ns.length)).bind fun _ => .done ns

theorem inputs_iff :
    Trace inputs () ns () ↔ NanInputs.inputs = some ns ∧
      ns = List.replicate ns.length Number.nan ∧
      (List.range ns.length).all NanInputs.arithmetic = true := by
  rw [inputs,KeyedSchedule.joined]
  constructor
  · rintro ⟨actual,⟨⟩,got,rest⟩
    obtain ⟨eq,ran⟩ := KeyedSchedule.checked.mp rest
    obtain ⟨⟨⟩,⟨⟩,valid,done⟩ := KeyedSchedule.joined.mp ran
    cases (KeyedSchedule.finish.mp done).1
    rw [Trace,Query.trace,numbers_eq] at got
    exact ⟨got,eq,(Query.every index_iff _).mp (Query.trace.mp valid)⟩
  · rintro ⟨got,eq,valid⟩
    refine ⟨ns,(),?_,?_⟩
    · rw [Trace,Query.trace,numbers_eq];exact got
    apply KeyedSchedule.checked.mpr
    refine ⟨eq,?_⟩
    apply KeyedSchedule.joined.mpr
    exact ⟨(),(),Query.trace.mpr ((Query.every index_iff _).mpr valid),
      KeyedSchedule.finish.mpr ⟨rfl,rfl⟩⟩

def Checked (c : Container) :=
  ∃ ns, Trace inputs () ns () ∧ ∀ reg id,
    Trace (actions reg (NanInputs.kind c) id (visits (NanInputs.kind c) id 0 ns.length))
      [] () (before (NanInputs.kind c) ns.length)

theorem checked_iff : Checked c ↔ NanInputs.Checked c := by
  constructor
  · rintro ⟨_,ok,all⟩
    obtain ⟨got,same,valid⟩ := inputs_iff.mp ok
    exact ⟨_,got,same,valid,fun reg id => actions_iff.mp (all reg id)⟩
  · rintro ⟨_,got,same,valid,all⟩
    exact ⟨_,inputs_iff.mpr ⟨got,same,valid⟩,fun reg id => actions_iff.mpr (all reg id)⟩

def NaNPass (strict : Bool) (effective : String) :=
  ∃ ts c, LexedWith KeyedValid.lexAll strict effective ts ∧ NanInputs.parse ts = some c ∧ Checked c

theorem nan_pass_iff {src : String} : NaNPass strict src ↔ NanInputs.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => checked_iff

theorem nanPassBoth {src header body : String} {ts : KeyedValid.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedValid.lexAll body = .ok ts) (read : NanInputs.parse ts = some c)
    (mode : Bool) : NaNPass mode (script mode src) :=
  ⟨ts,c,lexedWith KeyedValid.lexAll bind comment lex mode,read,checked_iff.mpr (NanInputs.checked c)⟩

end JsProof.Test262.KeyedValidComposition
