import Test262TypedWindowAliasRealm

/-!
A full slice or a subarray with an omitted end. Preserve the three
different assertion shapes and the literal data used after each assignment.
Only the mutation scripts explicitly request mutable factories.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowAlias
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot Filled region)
open TypedSetCopy (Contents)
open TypedArrays.Window (Method Request Span Bound)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedWindow (output op rebase post)
open TypedArraySetup (factories tracks)

inductive Probe where
  | property (method : Method) (expected : Bool)
  | metadata (expected : Column)
  | shared (left : Datum) (view : Column) (right : Datum) (source : Column)
  deriving Repr, Lean.ToExpr

def Probe.method : Probe → Method
  | .property m _ => m
  | _ => .subarray

def Probe.request : Probe → Request
  | .property .slice _ => ⟨.slice,.undef,.undef⟩
  | .property .subarray _ => ⟨.subarray,num 0,.undef⟩
  | _ => ⟨.subarray,num 1,.undef⟩

def Probe.start : Probe → Nat
  | .property .. => 0
  | _ => 1

def Probe.added : Probe → Bool
  | .property .. => true
  | _ => false

def Probe.mutableOnly : Probe → Bool
  | .shared .. => true
  | _ => false

def Probe.span (q : Probe) (n : Nat) (auto : Bool) : Span :=
  ⟨q.start,n,decide (q.method = .subarray) && auto⟩

def Probe.plan (q : Probe) (n : Nat) (auto : Bool) : Bool :=
  match TypedWindow.evaluate .absent n auto q.request with
  | some (.normal cut,_) => decide (cut = q.span n auto)
  | _ => false

def Probe.check (xs : Column) (e : Element) : Probe → Bool
  | .property _ expected => !expected
  | .metadata ys => decide (ys = xs)
  | .shared x ys y zs => allowed e x && allowed e y && decide (2 < xs.length ∧
      ys = (xs.set 1 x).drop 1 ∧ zs = changes xs x y)

inductive Area where
  | own | values
  deriving Repr, Lean.ToExpr, DecidableEq

def Probe.area : Probe → Area
  | .property .. => .own
  | _ => .values

structure Program where
  input : Input
  probe : Probe
  deriving Repr, Lean.ToExpr

abbrev Tokens := TypedCallback.Tokens
def lexAll := TypedCallback.lexAll
end JsProof.Test262.TypedWindowAlias
