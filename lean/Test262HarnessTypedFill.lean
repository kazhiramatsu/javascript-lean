import Test262TypedArrayConversionIntrinsic
import Test262AsyncFromSyncSyntax

/-!
The single-row conversion callback initializes a fresh one-element typed array, performs fill through the inherited method and observes its final indexed value. Each constructor receives the preceding byte store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessTyped
open Objects Objects.DataViews
open Values (Number Text Datum)
open TypedArrayFamily (Features Family firstFresh)
open ByteConversions (Field Row)
open TypedArrayConversion (element Device Method Written seed)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

abbrev lex := AsyncFromSync.lexAll
abbrev Store := TypedArrayBrands.Store

structure Program where
  value : Nat
  table : List (Field × Nat)
  initial : Nat
  deriving Repr, Lean.ToExpr

def decimal (n : Nat) := Datum.number (.ofNat n)

def expected (f : Field) : List (Field × Nat) → Option Datum
  | [] => none
  | (k,n)::xs => if f = k then some (decimal n) else expected f xs

def callback (p : Program) (f : Field) : Bool :=
  match expected f p.table with
  | none => false
  | some y => decide (seed y = decimal p.initial) && ByteConversions.row f (decimal p.value) y

def Checked (p : Program) (f : Field) :=
  ∃ y, expected f p.table = some y ∧ seed y = decimal p.initial ∧ Row f (decimal p.value) y

theorem callback_iff : callback p f = true ↔ Checked p f := by
  rw [callback,Checked]
  cases found : expected f p.table with
  | none =>
    constructor
    · intro bad;cases bad
    · rintro ⟨y,bad,_⟩;cases bad
  | some y =>
    rw [Bool.and_eq_true,decide_eq_true_eq,ByteConversions.row_iff]
    exact ⟨fun ok => ⟨_,rfl,ok⟩,fun ⟨_,eq,proof⟩ => by cases eq;exact proof⟩

def approved (p : Program) := ByteConversions.fields.all (callback p)

theorem all_fields {xs : List Field} : xs.all (callback p) = true ↔ ∀ f ∈ xs, Checked p f := by
  induction xs with
  | nil => exact ⟨(fun _ _ h => by cases h),fun _ => rfl⟩
  | cons a as ih =>
    rw [List.all_cons,Bool.and_eq_true,callback_iff,ih]
    constructor
    · rintro ⟨head,tail⟩ f member
      cases member with
      | head => exact head
      | tail _ rest => exact tail f rest
    · intro every
      exact ⟨every _ (.head _),fun f h => every f (.tail _ h)⟩

theorem approved_iff : approved p = true ↔ ∀ f, Checked p f := by
  rw [approved,all_fields]
  exact ⟨fun get f => get f (by cases f <;> decide),fun get f _ => get f⟩

structure Filled (p : Program) (d : Device) (little : Bool) (h k : Bytes) : Prop where
  method : Method d "fill"
  length : d.array.record.length = some 1
  name : (element d.field).name = d.field.name ++ "Array"
  writes : ∃ y u, expected d.field p.table = some y ∧
    seed y = decimal p.initial ∧ seed y ≠ y ∧
    Written d little (seed y) (seed y) h u ∧
    Written d little (decimal p.value) y u k ∧
    d.array.get d.field.format little 0 k = .primitive y

theorem filled {p f} (ok : Checked p f) {s : Store} (room : firstFresh ≤ s.next)
    (little : Bool) (h : Bytes) :
    ∃ k, Filled p ⟨s,f,false⟩ little h k := by
  obtain ⟨y,found,initial,row⟩ := ok
  have live := TypedArrayConversion.ordinary room f
  obtain ⟨u,before⟩ := live.write (TypedArrayConversion.seed_survives _ y) little h
  obtain ⟨k,after⟩ := live.write row little u
  exact ⟨k,(TypedArrayConversion.methods _).1,TypedArrays.Fixed.length _,
    (TypedArrayConversion.signature f).1,
    ⟨y,u,found,initial,TypedArrayConversion.seed_nontrivial _,before,after,after.read⟩⟩

inductive Steps (p : Program) (little : Bool) :
    Store → Bytes → List Field → Store → Bytes → Nat → Prop where
  | done : Steps p little s h [] s h 0
  | fill (operation : Filled p ⟨s,f,false⟩ little h u)
      (rest : Steps p little (Device.after ⟨s,f,false⟩) u fs t k n) :
      Steps p little s h (f::fs) t k (n+1)

theorem execute {p} (ok : approved p = true) (little : Bool) {s : Store} (room : firstFresh ≤ s.next)
    (h : Bytes) (xs : List Field) :
    ∃ t k, Steps p little s h xs t k xs.length := by
  induction xs generalizing s h with
  | nil => exact ⟨s,h,.done⟩
  | cons f fs ih =>
    obtain ⟨u,write⟩ := filled (approved_iff.mp ok f) room little h
    obtain ⟨t,k,tail⟩ := ih ((TypedArrayConversion.ordinary room f).fresh room) u
    exact ⟨t,k,.fill write tail⟩

structure Runs (p : Program) : Prop where
  all : ∀ f, Checked p f
  selected : ∀ features : Features, features.direct = [.passthrough]
  operations : ∀ half little, (TypedArrayConversion.fields half).map element =
      Family.numeric.elements half ∧
    ∃ t k, Steps p little TypedArrayInstances.initial zeros (TypedArrayConversion.fields half)
      t k (if half then 10 else 9)

theorem runs_iff : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    refine ⟨approved_iff.mp ok,Features.only_passthrough,?_⟩
    intro half little
    refine ⟨TypedArrayConversion.constructors half,?_⟩
    have done := execute ok little (s := TypedArrayInstances.initial)
      (Nat.le_of_eq TypedArrayInstances.initial_next.symm) zeros (TypedArrayConversion.fields half)
    cases half <;> exact done
  · exact fun good => approved_iff.mpr good.all

end JsProof.Test262.HarnessTyped
