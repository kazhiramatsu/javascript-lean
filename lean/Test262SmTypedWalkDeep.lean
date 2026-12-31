import Test262SmTypedWalkTrace
import Test262HarnessDeepRun

/-!
The deepEqual helper sees only dense arrays of primitive numbers, nested entry pairs and two enumerable result fields. Each comparison allocates fresh objects with a fresh cache, independently of the other assertions. Run the actual helper abstraction for both Script modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedWalk
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (source Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)

abbrev Term := HarnessDeep.Expr

def element : Row → Term
  | .single d => .literal d
  | .pair i d => .array [.literal (cell i),.literal d]


/-- The structural branch of HarnessDeep sorts single-unit keys. For these
two keys taking the first unit is injective, preserves their lexical order
and leaves all descriptors and values unchanged on both sides. -/
def names : List Text := [[118],[100]]

def initialUnit : Key → Key
  | .string (u::_) => .string [u]
  | k => k

theorem result_fields (proto : ObjectId) (v : V) (done : Bool) :
    let o := IteratorResult.object proto v done
    o.properties = [(key "value",.fresh v),(key "done",.fresh (flag done))] ∧
    HarnessDeep.install names [v,flag done] {prototype := some proto} =
      some {o with properties := o.properties.map (fun e => (initialUnit e.1,e.2))} ∧
    [100] < (show List Nat from [118]) ∧ ascii "done" < ascii "value" ∧
    HarnessDeep.sort [118,100] = [100,118] := by
  exact ⟨rfl,rfl,by decide,by decide,rfl⟩

def result : Option Row → Term
  | some x => .fields names [element x,.literal (.flag false)]
  | none => .fields names [.literal .undef,.literal (.flag true)]

def array (xs : List Row) := HarnessDeep.Expr.array (xs.map element)

def checked (x y : Term) : Bool :=
  (HarnessDeep.check false HarnessDeep.initial false x y).isSome &&
  (HarnessDeep.check true HarnessDeep.initial false x y).isSome

def Deep (x y : Term) : Prop :=
  ∀ strict, ∃ t, HarnessDeep.check strict HarnessDeep.initial false x y = some t ∧
    HarnessDeep.Observed strict HarnessDeep.initial x y false t

theorem present {α : Type} {o : Option α} : o.isSome = true ↔ ∃ a, o = some a := by
  cases o with
  | none => exact ⟨(fun h => nomatch h),fun ⟨_,h⟩ => nomatch h⟩
  | some a => exact ⟨fun _ => ⟨a,rfl⟩,fun _ => rfl⟩

theorem checked_iff : checked x y = true ↔ Deep x y := by
  rw [checked,Bool.and_eq_true]
  constructor
  · intro ok strict
    have h : (HarnessDeep.check strict HarnessDeep.initial false x y).isSome = true := by
      cases strict
      · exact ok.1
      · exact ok.2
    obtain ⟨t,seen⟩ := present.mp h
    exact ⟨_,seen,HarnessDeep.observed seen⟩
  · intro ok
    obtain ⟨_,a,_⟩ := ok false
    obtain ⟨_,b,_⟩ := ok true
    exact ⟨present.mpr ⟨_,a⟩,present.mpr ⟨_,b⟩⟩

def manual : List Row → List Row → Bool
  | [],[] => checked (result none) (result none)
  | a::xs,b::ys => checked (result (some a)) (result (some b)) && manual xs ys
  | _,_ => false

inductive Manual : List Row → List Row → Prop where
  | done : Deep (result none) (result none) → Manual [] []
  | next : Deep (result (some a)) (result (some b)) → Manual xs ys → Manual (a::xs) (b::ys)

theorem Manual.holds (h : Manual xs ys) : manual xs ys = true := by
  induction h with
  | done done => exact checked_iff.mpr done
  | next head _ ih => exact (Bool.and_eq_true _ _).mpr ⟨checked_iff.mpr head,ih⟩

theorem manual_iff : manual xs ys = true ↔ Manual xs ys := by
  refine ⟨?_,Manual.holds⟩
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact fun h => .done (checked_iff.mp h)
    | cons => exact fun h => nomatch h
  | cons a xs ih =>
    cases ys with
    | nil => exact fun h => nomatch h
    | cons b ys =>
      intro h
      obtain ⟨head,tail⟩ := (Bool.and_eq_true _ _).mp h
      exact .next (checked_iff.mp head) (ih tail)

end JsProof.Test262.SmTypedWalk
