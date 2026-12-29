import Test262TypedLocaleFormatLiteral
import Test262TypedInternalKeys

/-!
Only the host's primitive number/BigInt formatting is abstract. It may
return any sequence of UTF-16 code units fitting a String. A comparison
uses one stable locale for its source expression and typed call. Internal
length tests impose no fixed numeric text.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open TypedArrays.Locale (Ran)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Lookup)
open TypedArrayBrands (Entry resolve)
open Conversion (toStringKey valueOfKey)
open TypedJoin (ReadFrom)

open TypedArrays.Locale (formed from_pieces)
open ArrayJoin (Picks render)
open TypedInternal (Installed installed typedReads count)
open Literal (textValue)

def numeric : Datum → Bool
  | .number _ | .big _ => true
  | _ => false

def ops (s : Snapshot) (format : Datum → Text) : TypedArrays.Locale.Ops Unit where
  base := TypedJoin.base s
  invoke h v _ := do
    let .primitive d := v | none
    guard (numeric d)
    return (.normal (textValue (format d)),h)
  text := Literal.plain

def initial : Heap Unit := ⟨[],()⟩

variable {a : Snapshot} {i : Nat} {x : Datum} {xs : Column}
  {format : Datum → Text} {sep : Text} {args : List V}

theorem single (kind : numeric x = true) :
    ArrayJoin.element ((ops a format).adapt args) initial (.primitive x) =
      some (.normal (format x),initial) := by
  cases x with
  | number | big => rfl
  | _ => cases kind

theorem ordered (items : ReadFrom a i xs) (kind : xs.all numeric = true) :
    Picks ((ops a format).adapt args) a.record.id initial i (xs.map format) initial := by
  induction xs generalizing i with
  | nil => exact .done
  | cons d xs ih =>
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp kind
    exact .more (items 0 d rfl _ initial) (single head) (ih items.tail rest)

def Sized (xs : Column) (format : Datum → Text) (sep : Text) :=
  Text.Representable sep ∧ (∀ x, Text.Representable (format x)) ∧
    (render sep 0 [] (xs.map format)).length ≤ 9007199254740991

theorem returned (size : a.record.length = some xs.length)
    (slots : Indexed a.record a.little a.bytes xs)
    (kind : xs.all numeric = true) (fits : Sized xs format sep) :
    Ran (ops a format) a.record initial sep args
      (.normal (render sep 0 [] (xs.map format)),initial) xs.length := by
  have picks := ordered (args:=args) (format:=format) (TypedJoin.readFrom slots) kind
  have live : a.record.length = some (xs.map format).length := by rw [List.length_map];exact size
  have trace := from_pieces live picks fits.2.2
  rw [List.length_map] at trace
  exact trace

theorem avoided (slots : Indexed a.record a.little a.bytes xs) (small : xs.length ≤ 10)
    (kind : xs.all numeric = true) (fits : Sized xs format sep) (start : Nat) :
    Visits ((ops a format).adapt args) ⟨a.record.id,xs.length,sep⟩ initial 0 []
      (.normal (render sep 0 [] (xs.map format)),initial) xs.length ∧
    count 0 xs.length start = start := by
  have hit := formed (p:=⟨a.record.id,xs.length,sep⟩)
    (ordered (args:=args) (format:=format) (TypedJoin.readFrom slots) kind)
    (by rw [List.length_map,Nat.zero_add]) fits.2.2
  rw [List.length_map] at hit
  exact ⟨hit,typedReads start hit (Nat.le_trans small (by decide)) (Nat.zero_le _)⟩

def Term (s : Snapshot) (format : Datum → Text) (i : Nat) (out : Text) :=
  ∃ d, (ops s format).base.get initial s.record.id (Assign.indexKey i) =
      some (.normal (.primitive d),initial) ∧
    (ops s format).invoke initial (.primitive d) [] = some (.normal (textValue out),initial) ∧
    Literal.plain initial (textValue out) = some (.normal out,initial)

theorem term (slots : Indexed a.record a.little a.bytes xs)
    (kind : xs.all numeric = true) (hit : atIndex xs i = some x) :
    Term a format i (format x) := by
  have mem : ∀ (xs : Column) (i : Nat), atIndex xs i = some x → x ∈ xs := by
    intro ys
    induction ys with
    | nil => intro i bad;cases bad
    | cons y ys ih =>
      intro i ok
      cases i with
      | zero => cases ok;exact .head _
      | succ i => exact .tail _ (ih i ok)
  have valid := (Values.checked_all _ _).mp kind x (mem xs i hit)
  refine ⟨x,slots i x hit _ _ initial 1,?_,rfl⟩
  cases x with
  | number | big => rfl
  | _ => cases valid

def Expressed (s : Snapshot) (format : Datum → Text) (sep result : Text) :=
  Literal.ReadsSeparator sep ∧ ∃ x y z,
    Term s format 0 x ∧ Term s format 1 y ∧ Term s format 2 z ∧
    result = x ++ sep ++ y ++ sep ++ z

theorem expressed (slots : Indexed a.record a.little a.bytes xs)
    (kind : xs.all numeric = true) (three : xs.length = 3) (fits : Sized xs format sep) :
    Expressed a format sep (render sep 0 [] (xs.map format)) := by
  refine ⟨Literal.reads fits.1.2,?_⟩
  match xs with
  | [x,y,z] =>
    exact ⟨format x,format y,format z,term slots kind rfl,term slots kind rfl,
      term slots kind rfl,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => cases three
end JsProof.Test262.TypedLocaleFormat
