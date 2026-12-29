import Test262TypedRABWindowSyntax

/-!
Preserve the distinction between (i) failed validation by slice
and (ii) a zero source length used to compute subarray's range.
The latter may still fail while constructing the result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABWindow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open TypedArrays.Window (Method Span)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (atIndex concrete projected normalize emitted cells)
open IteratorStable (Module Action Part Grammar)
open KeyedTable.Read (take text word datum Reader number)
open IteratorResize.Read (nat name throwing)
open TypedSpeciesDefault (fresh)

open TypedArrays.Window (Request Prepared)

def initial : Heap Unit := ⟨[],()⟩

-- The parser admits only an omitted argument or a primitive Number.
def ops : TypedArrays.Ranges.Ops Unit where
  check _ := none
  scalar _ _ := none
  number h
    | .primitive .undef => some (.normal .nan,h)
    | .primitive (.number n) => some (.normal n,h)
    | _ => none

def request (q : Query) : Request :=
  ⟨q.method,if q.method = Method.slice then .undef else .primitive (.number q.start),.undef⟩

def cut (q : Query) (r : Region) (s : Buffer) : Span :=
  let n := cells r s
  let arg := if q.method = Method.slice then Number.nan else q.start
  ⟨ArrayEdit.relative n (ArraySearch.truncate arg),n,
    decide (q.method = .subarray ∧ r.count = none ∧ (request q).stop = .undef)⟩

def sub (r : Region) (a : Span) : Region := ⟨r.offset+a.first,a.fixed⟩

def equal (s : Buffer) (big : Bool) (i : Nat) : List Datum → Bool
  | [] => true
  | d::ds => decide (i < s.size) && decide (normalize (emitted big (s.cell i)) = some d)
             && equal s big (i+1) ds

def successful (r : Region) (s : Buffer) (a : Span) : Method → Bool
  | .slice => (r.length s.size).isSome
  | .subarray => decide ((sub r a).length s.size = some a.count)

def sameRegion (r t : Region) := decide (r.offset = t.offset ∧ r.count = t.count)

def Query.check (q : Query) (r : Region) (s : Buffer) (big : Bool) :=
  let a := cut q r s
  successful r s a q.method && decide (a.count = q.want.length) &&
    equal s big (r.offset+a.first) q.want

def Query.accept (vs : Views) (s : Buffer) (big : Bool) (q : Query) :=
  let r := vs.get q.view
  match q.use with
  | .current => q.check r s big
  | .save => q.check r s big &&
      (decide (q.method = Method.slice) || sameRegion (sub r (cut q r s)) r)
  | .raises =>
    match q.method with
    | .slice => (r.length s.size).isNone
    | .subarray => ((sub r (cut q r s)).length s.size).isNone
  | .savedValues => true
  | .savedLength n => decide (cells r s = n)

def test (vs : Views) (s : Buffer) (q : Query) :=
  q.accept vs s false && q.accept vs s true

variable {s : Buffer} {r : Region} {e : Element} {le : Bool} {b : Block} {q : Query}

theorem captured (image : Image e le s b)
    (live : q.method = Method.slice → (r.length s.size).isSome = true) :
    Prepared ops (r.record e b) (request q) initial (.normal (cut q r s),initial) := by
  have len : TypedArrays.Window.snapshot (r.record e b) q.method = some (cells r s) := by
    unfold cells
    cases m : q.method with
    | slice =>
      rw [TypedArrays.Window.snapshot,IteratorResize.measured image]
      have someLen := live m
      cases valid : r.length s.size with
      | none => rw [valid] at someLen;cases someLen
      | some => rfl
    | subarray => rw [TypedArrays.Window.snapshot,IteratorResize.measured image]
  refine .convert len (TypedArrays.Window.converted_iff.mp ?_)
  cases q with
  | mk _ _ m _ _ => cases m <;> rfl

theorem cut_inside (q : Query) (r : Region) (s : Buffer) :
    (cut q r s).first ≤ cells r s := ArrayEdit.relative_le _ _

theorem same_region {t : Region} (eq : sameRegion r t = true) : r = t := by
  obtain ⟨off,count⟩ := of_decide_eq_true eq
  cases r;cases t
  exact congr (congrArg Region.mk off) count

theorem accepted {vs : Views} (ok : test vs s q = true) (big : Bool) :
    q.accept vs s big = true := by
  have both := Bool.and_eq_true_iff.mp ok
  cases big
  · exact both.1
  · exact both.2
end JsProof.Test262.TypedRABWindow
