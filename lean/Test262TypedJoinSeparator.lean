import Test262TypedJoinLoop

/-!
A fresh separator object lives in the local conversion heap. A disabled
toString must be skipped before valueOf. Abrupt calls retain both their
call event and the freshly allocated error.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoin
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
open TypedArrays.Join (Joined)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Sequence sequence)

open TypedWindow (Memory Event emit raise)
open Conversion (toStringKey valueOfKey)
open TypedArrays.Join (type_error abrupt)

inductive Separator where
  | primitive (d : Datum)
  | symbol
  | blank
  | own (s : Text)
  | fallback (s : Text)
  | throwing
  deriving Repr, Lean.ToExpr

def idArg := 3

def separatorObject (sep : Separator) : Object :=
  let base : Object := {prototype:=some 0}
  match sep with
  | .own _ => base.put toStringKey (.fresh (.object 4))
  | .fallback _ => (base.put toStringKey (.fresh .undef)).put valueOfKey (.fresh (.object 5))
  | .throwing => base.put toStringKey (.fresh (.object 6))
  | _ => base

def initial (sep : Separator) : Memory :=
  ⟨[TypedRange.root,{}, {},separatorObject sep,{}, {}, {}, {}, {}],[]⟩

def argument : Separator → V
  | .symbol => .symbol TypedWindow.symId
  | .primitive d => .primitive d
  | _ => .object idArg

def call (sep : Separator) : Calls (List Event) := fun fn self args h =>
  let t := emit h fn self args
  if args = [] ∧ self = .object idArg then
    match fn,sep with
    | 1,_ => (.normal self,t)
    | 2,_ => (.normal (str "[object Object]"),t)
    | 4,.own s | 5,.fallback s => (.normal (.primitive (.text s)),t)
    | 6,.throwing => raise t
    | _,_ => (.typeError,t)
  else (.typeError,t)

def convert (sep : Separator) : Conversion.Operations (List Event) where
  get h i k := get (call sep) h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object 1 ∨ v = .object 2 ∨ v = .object 4 ∨
    v = .object 5 ∨ v = .object 6)
  call h v self args := do
    let .object i := v | none
    return call sep i self args h

def delimiter (sep : Separator) : Option (Outcome (List Event) Text) :=
  match argument sep with
  | .primitive .undef => some (.normal [44],initial sep)
  | v => Strings.toText (strings (convert sep)) (initial sep) v

theorem delimiter_eq (a : Snapshot) (sep : Separator) :
    ArrayJoin.delimiter (ops (convert sep) a) (initial sep) (argument sep) = delimiter sep := by
  cases sep with
  | primitive d => cases d <;> rfl
  | _ => rfl

theorem fallback (s : Text) :
    Conversion.Exotic.Converts (convert (.fallback s)) Symbols.Constant.toPrimitive.id
      (initial (.fallback s)) (some .string) (.object idArg)
      (.normal (.primitive (.text s)),emit (initial (.fallback s)) 5 (.object idArg) []) :=
  Conversion.Exotic.run_iff.mp rfl

theorem custom (s : Text) :
    Conversion.Exotic.Converts (convert (.own s)) Symbols.Constant.toPrimitive.id
      (initial (.own s)) (some .string) (.object idArg)
      (.normal (.primitive (.text s)),emit (initial (.own s)) 4 (.object idArg) []) :=
  Conversion.Exotic.run_iff.mp rfl

theorem blank :
    Conversion.Exotic.Converts (convert .blank) Symbols.Constant.toPrimitive.id
      (initial .blank) (some .string) (.object idArg)
      (.normal (str "[object Object]"),emit (initial .blank) 2 (.object idArg) []) :=
  Conversion.Exotic.run_iff.mp rfl

def thrown (α : Type) : Outcome (List Event) α :=
  (.throwValue (.object (initial .throwing).nodes.length),
    (raise (emit (initial .throwing) 6 (.object idArg) [])).2)

theorem throwing : delimiter .throwing = some (thrown Text) := rfl

variable {a : Snapshot} {n : Nat}

theorem fails (live : a.record.length = some n) :
    Joined (ops (convert .throwing) a) a.record (initial .throwing) (argument .throwing)
      (thrown Text) :=
  abrupt live ((delimiter_eq _ _).trans throwing)

theorem symbol (live : a.record.length = some n) :
    Joined (ops (convert .symbol) a) a.record (initial .symbol) (argument .symbol)
      (.typeError,initial .symbol) :=
  type_error live (delimiter_eq _ _)

theorem joined {xs : Column} {d : Separator} {sep s : Text} {t : Memory}
    (live : a.record.length = some xs.length) (seen : Indexed a.record a.little a.bytes xs)
    (coerced : delimiter d = some (.normal sep,t)) (output : fold sep 0 [] xs = some s) :
    Joined (ops (convert d) a) a.record (initial d) (argument d) (.normal s,t) :=
  .live live (.normal ((delimiter_eq _ _).trans coerced)
    ⟨xs.length, visited (readFrom seen) (Nat.zero_add _).symm output⟩)
end JsProof.Test262.TypedJoin
