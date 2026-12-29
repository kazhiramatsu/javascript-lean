import Test262TypedWithResizeSyntax

/-!
A resize happens during exactly one user conversion. The callback event
stores the new size in element units. The refinement ties that event to
an actual successful unshared ArrayBuffer.resize and both snapshots.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedTracking (Shape Origin Transition Seen snap witness layout)
open TypedSetGate (isBig)
open TypedWith (Image Copied input)
open TypedSpan (Every every)
open TypedCallback.Read (nat increment)

abbrev Event := Nat × V × List V × Nat
abbrev Memory := Heap (List Event)

def start : Memory :=
  ⟨[{},({prototype:=some 0} : Object).put Conversion.valueOfKey (.fresh (.object 2)),{}],[]⟩

def resized (p : Program) (h : Memory) : Memory := {h with extra:=(2,.object 1,[],p.shape.next)::h.extra}

def current (p : Program) (h : Memory) : Option Nat :=
  match h.extra with
  | [] => some p.shape.count
  | (_,_,_,n)::_ => some n

def index (p : Program) : V := if p.inIndex then .object 1 else .primitive p.index
def value (p : Program) : V := if p.inIndex then .primitive p.replacement else .object 1
def returned (p : Program) := if p.inIndex then p.index else p.replacement

def coerce (p : Program) : Conversion.Operations (List Event) where
  get h i k := get (fun _ _ _ t => (.typeError,t)) h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object 2)
  call h fn self args := do
    guard (fn = .object 2 ∧ self = .object 1 ∧ args = [] ∧ h.extra = [] ∧ p.shape.next ≤ p.shape.maximum)
    return (.normal (.primitive (returned p)),resized p h)

def machine (p : Program) := TypedRange.operations (current p) (coerce p) (isBig p.family)
def execute (p : Program) := plan (machine p) start (index p) (value p)

def floating : Element → Bool
  | .float16 | .float32 | .float64 => true
  | _ => false

theorem classified {e : Element} {half : Bool} (member : e ∈ Family.numeric.elements half) :
    floating e = true ↔ e ∈ TypedArrayFamily.floats half := by
  cases half with
  | false =>
    have away := ((Family.numeric.admitted _ _).mp member).2
    cases e <;> first | decide | exact False.elim (away.elim Bool.false_ne_true (fun h => h rfl))
  | true => cases e <;> decide

def blank (e : Element) : Datum := .number (if floating e then .nan else .posZero)

def expected (e : Element) : OutcomeClaim → Option Column
  | .returned ys => some ys
  | .blanks x => some [x,blank e,blank e]
  | _ => none

def result (p : Program) (e : Element) (k : Nat) :=
  normalize e (input (p.shape.final e) k p.replacement 0 p.shape.count)

def outcome (a : Profile) (p : Program) (e : Element) (q : Plan) : Bool :=
  match q with
  | .range => decide (p.result = .rangeError)
  | .copy n k v =>
    decide (n = p.shape.count ∧ v = p.replacement) &&
    match expected e p.result with
    | some xs => decide (result p e k = some xs)
    | none => decide (a = .draft ∧ p.result = .typeError ∧ p.shape.count = 3 ∧
        p.shape.next = 1 ∧ k = 0 ∧ TypedArrayWrite.isBig e = true ∧
        TypedColumn.lane e p.replacement = some p.replacement)

def claims (p : Program) (e : Element) :=
  p.before.all (fun xs => decide (xs = p.shape.initial e)) &&
  p.after.all (fun xs => decide (xs = p.shape.final e))

def accepts (a : Profile) (p : Program) (q : Plan) (e : Element) :=
  decide (TypedArrayWrite.isBig e = isBig p.family) && p.shape.check e &&
  claims p e && outcome a p e q

def verify (a : Profile) (p : Program) :=
  decide (p.family ≠ .all ∧ p.shape.fits) &&
  match execute p with
  | some (.normal q,t) =>
    decide (t = resized p start) && (kinds a p.family true).all (accepts a p q)
  | _ => false

variable {p : Program} {e : Element} {a : Profile}

structure Selected (a : Profile) (p : Program) (q : Plan) : Prop where
  legal : p.shape.fits
  family : p.family ≠ .all
  conversion : Checked (machine p) start (index p) (value p) (.normal q,resized p start)
  callback : (coerce p).call start (.object 2) (.object 1) [] =
    some (.normal (.primitive (returned p)),resized p start)
  count : (resized p start).extra.length = 1
  before : (machine p).check start = some p.shape.count
  after : (machine p).check (resized p start) = some p.shape.next
  each : ∀ e ∈ kinds a p.family true, accepts a p q e = true

theorem callback (ok : p.shape.fits) :
    (coerce p).call start (.object 2) (.object 1) [] =
      some (.normal (.primitive (returned p)),resized p start) := by
  change (guard _ : Option Unit) >>= _ = _
  rw [guard,ite_eq_left ⟨rfl,rfl,rfl,rfl,ok.2.1⟩]; rfl

theorem selected (ok : verify a p = true) : ∃ q, Selected a p q := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨family,legal⟩,done⟩ := ok
  cases eq : execute p with
  | none => rw [eq] at done;cases done
  | some result =>
    rw [eq] at done
    obtain ⟨head,last⟩ := result
    cases head with
    | typeError | throwValue _ => cases done
    | normal q =>
      obtain ⟨state,all⟩ := Bool.and_eq_true_iff.mp done
      have ending := of_decide_eq_true state
      subst last
      exact ⟨q,legal,family,TypedArrays.Replacement.checked_iff.mp eq,
        callback legal,rfl,rfl,rfl,(checked_all _ _).mp all⟩
end JsProof.Test262.TypedWithResize
