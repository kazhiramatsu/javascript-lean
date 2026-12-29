import Test262TypedLocaleCaptureBox

/-!
Rebuild a second typed array from the saved receiver list. Its input
is the primitive sequence recovered from the exact two bindings in
both Script modes. Compare lengths and all decoded indexed entries.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleCapture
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
open TypedLocale (Site)
open TypedLocaleTag (Return)
open ArrayCallback (BindsThis)
open Assign (indexKey lengthKey)
abbrev Program := TypedLocaleTag.Program
abbrev Tokens := Lex.Tokens
def lexAll := TypedLocaleTag.lexAll
def parse := TypedLocaleTag.Read.program true

def secondary (a : Input) : TypedArrayIndex.Sample := {a.sample with via:=false}

def verify (p : Program) :=
  TypedLocaleTag.verify p && (secondary p.input).check &&
    p.input.cells.all TypedLocaleFormat.numeric && decide (p.site = .direct)

def Saved (p : Program) (t : TypedLocale.Memory) :=
  ∃ x y, p.input.cells = [x,y] ∧ t.extra.seen = [.primitive x,.primitive y] ∧
    ∀ strict, Pair strict (.primitive x) (.primitive y)

theorem saved {p : Program} {s : Snapshot} {t : TypedLocale.Memory}
    (done : Return p s t) (two : p.input.cells.length = 2)
    (numbers : p.input.cells.all TypedLocaleFormat.numeric = true) : Saved p t := by
  have order := done.record.2.2.2.1
  match eq : p.input.cells with
  | [x,y] =>
    rw [eq] at numbers order
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp numbers
    exact ⟨x,y,eq,order,fun strict => captured strict x y first (Bool.and_eq_true_iff.mp rest).1⟩
  | [] | [_] | _::_::_::_ => rw [eq] at two;cases two

def Compared (a b : Snapshot) :=
  a.record.length = b.record.length ∧ ∀ i, i < a.record.length.getD 0 →
    a.value i = b.value i

theorem compared {p : Program} {e : Element} {f : Factory} {le : Bool} {mem other : Bytes}
    (first : TypedArrayIndex.Prepared p.input.sample e f le mem)
    (next : TypedArrayIndex.Prepared (secondary p.input) e .passthrough le other) :
    Compared (p.input.sample.snapshot e f le mem)
      ((secondary p.input).snapshot e .passthrough le other) := by
  refine ⟨first.length.trans next.length.symm,fun i hit => ?_⟩
  change i < (p.input.sample.record e f).length.getD 0 at hit
  rw [first.length] at hit
  obtain ⟨x,seen⟩ := TypedArrayIndex.in_range.mpr (show i < p.input.cells.length from hit)
  exact (first.liveValue rfl i seen).trans (next.liveValue rfl i seen).symm

structure Visit (p : Program) (e : Element) (f : Factory) : Prop where
  method : Lookup "toLocaleString" TypedLocale.standard (p.input.sample.request.layout e f)
    (p.input.sample.record e f).capacity
  execution : ∀ le, ∃ mem t other, TypedArrayIndex.Prepared p.input.sample e f le mem ∧
    Return p (p.input.sample.snapshot e f le mem) t ∧ Saved p t ∧
    TypedArrayIndex.Prepared (secondary p.input) e .passthrough le other ∧
    Compared (p.input.sample.snapshot e f le mem)
      ((secondary p.input).snapshot e .passthrough le other)

def Passed (p : Program) := p.site = .direct ∧ Roster p.input.family (Visit p)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨shape,direct⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨valid,numbers⟩ := Bool.and_eq_true_iff.mp shape
  obtain ⟨primary,second⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨sample,check⟩ := Bool.and_eq_true_iff.mp primary
  refine ⟨of_decide_eq_true direct,roster fun flags half e kind f maker =>
    ⟨TypedLocale.lookup _ _,fun le => ?_⟩⟩
  obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared (flags:=flags) (half:=half)
    (k:=e) (f:=f) sample kind maker le
  have two := TypedLocaleTag.length check
  have small : p.input.cells.length ≤ 10 := by rw [two];decide
  obtain ⟨t,done⟩ := TypedLocaleTag.checked (s:=p.input.sample.snapshot e f le mem) check
    ready.length (TypedJoin.indexed small ready)
  obtain ⟨other,built⟩ := TypedArrayIndex.prepared (flags:=⟨false,false,false⟩)
    (half:=half) (k:=e) (f:=.passthrough) second kind (.head _) le
  exact ⟨mem,t,other,ready,done,saved done two numbers,built,compared ready built⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedLocaleCapture
