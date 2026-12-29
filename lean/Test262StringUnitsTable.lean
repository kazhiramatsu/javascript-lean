import Test262StringUnitsCall
import ObjectArrayDenseForEach

/-!
Dense literal arrays retain their own data slots. At every allowed index, both ordinary Get operations return on the same heap for any possible accessor callbacks. The middle step either converts the left element through String.fromCharCode or uses its actual string value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringUnits
open Values (Text Number)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Heap Object Descriptor)
open Objects.Strings.Series (fromCode single addition Sum Singleton)
open AnnexProperty (allowed permit)

open Objects.ArrayCallback.Dense (buffer)
open Objects.Assign (indexKey)
open Objects.Arrays (maxLength slot)

inductive Column where
  | unicode | hex | code
  deriving Lean.ToExpr

def Column.left : Column → String
  | .unicode => "unicode"
  | .hex => "hex"
  | .code => "CharacterCode"

def Column.right : Column → String
  | .code => "NonEscapeCharacter"
  | _ => "character"

def Column.convert : Column → Bool
  | .code => true
  | _ => false

theorem names (c : Column) :
    c.left ≠ c.right ∧ c.left ≠ "index" ∧ c.right ≠ "index" := by
  cases c <;> decide

structure Table where
  column : Column
  xs : List Input
  ys : List Text
  last : Nat
  deriving Lean.ToExpr

def convert (code : Bool) (x : Input) : Option Text :=
  if code then call x else
    match x with
    | .text s => some s
    | .code _ => none

def Matched (code : Bool) (x : Input) (s : Text) :=
  if code then Invoke x s else x = .text s

theorem convert_iff : convert c x = some s ↔ Matched c x s := by
  cases c with
  | true => exact call_iff
  | false =>
    cases x with
    | code => exact ⟨(fun e => nomatch e),(fun e => nomatch e)⟩
    | text t =>
      exact ⟨(fun e => congrArg Input.text (Option.some.inj e)),
        (fun e => congrArg some (Input.text.inj e))⟩

def compare (code : Bool) : List Input → List Text → Option Unit
  | [],[] => some ()
  | x::xs,y::ys => do
    let v ← convert code x
    guard (v = y)
    compare code xs ys
  | _,_ => none

inductive Matches (code : Bool) : List Input → List Text → Prop where
  | done : Matches code [] []
  | step : Matched code x y → Matches code xs ys → Matches code (x::xs) (y::ys)

theorem compare_iff : compare code xs ys = some () ↔ Matches code xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => .done,fun _ => rfl⟩
    | cons => exact ⟨(fun bad => nomatch bad),(fun bad => nomatch bad)⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨(fun bad => nomatch bad),(fun bad => nomatch bad)⟩
    | cons y ys =>
      constructor
      · intro ok
        obtain ⟨v,read,ok⟩ := unpack ok
        obtain ⟨_,eq,ok⟩ := unpack ok
        rw [allowed eq] at read
        exact .step (convert_iff.mp read) (ih.mp ok)
      · intro ok
        cases ok with
        | step first rest =>
          exact repack (convert_iff.mpr first) (repack (permit rfl) (ih.mpr rest))

theorem Matches.length (ok : Matches code xs ys) : xs.length = ys.length := by
  induction ok with
  | done => rfl
  | step _ _ ih => exact congrArg Nat.succ ih

def text (s : Text) : V := .primitive (.text s)

theorem Matches.position (ok : Matches code xs ys) (index : i < xs.length) :
    ∃ x y, slot ((xs.map value).map some) i = some (value x) ∧
      slot ((ys.map text).map some) i = some (text y) ∧ Matched code x y := by
  induction ok generalizing i with
  | done => cases index
  | step first _ ih =>
    cases i with
    | zero => exact ⟨_,_,rfl,rfl,first⟩
    | succ i => exact ih (Nat.lt_of_succ_lt_succ index)

def Table.heap (p : Table) : Heap Unit :=
  ⟨[{},buffer (some 0) (p.xs.map value),buffer (some 0) (p.ys.map text)],()⟩

def DenseRead (h : Heap Unit) (id i : Nat) (v : V) : Prop :=
  ∀ callback : Objects.Calls Unit, Objects.Get callback h id (indexKey i) (.object id)
    1 (.normal v,h)

theorem dense {h : Heap Unit} {xs : List V} {id : Nat} (found : h.node id = some (buffer (some 0) xs))
    (bound : xs.length ≤ maxLength) (inside : i < xs.length)
    (hit : slot (xs.map some) i = some x) :
    DenseRead h id i x := by
  have size : (xs.map some).length ≤ maxLength := by rw [List.length_map];exact bound
  have own : (buffer (some 0) xs).own (indexKey i) = some (Descriptor.fresh x) := by
    rw [buffer,Objects.Arrays.build_slot _ _ size (Nat.lt_of_lt_of_le inside bound),hit];rfl
  exact fun _ => ⟨_,.own found own,.data⟩

def PairAt (p : Table) (i : Nat) :=
  ∃ x y, DenseRead p.heap 1 i (value x) ∧ Matched p.column.convert x y ∧
    DenseRead p.heap 2 i (text y)

theorem pair {p : Table} (ok : Matches p.column.convert p.xs p.ys)
    (bound : p.xs.length ≤ maxLength) (inside : i < p.xs.length) :
    PairAt p i := by
  obtain ⟨x,y,a,b,same⟩ := ok.position inside
  refine ⟨x,y,dense (xs := p.xs.map value) rfl ?_ ?_ a,same,
    dense (xs := p.ys.map text) rfl ?_ ?_ b⟩
  · rw [List.length_map]; exact bound
  · rw [List.length_map]; exact inside
  · rw [List.length_map,← ok.length]; exact bound
  · rw [List.length_map,← ok.length]; exact inside

end JsProof.Test262.StringUnits
