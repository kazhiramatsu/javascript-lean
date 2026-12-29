import Test262TypedLocaleFormatRead

/-!
The native formatter and separator are quantified. The explicit
expression and the actual indexed traversal have the same answer.
Getter installations preserve the method and yield zero calls.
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
open TypedInternal (Installed installed count)

def verify (p : Program) :=
  p.input.sample.check && p.input.cells.all numeric && decide (p.input.cells.length ≤ 10) &&
  match p.getter with
  | none => decide (p.input.cells.length = 3)
  | some n => decide (n = 0)

def Observed (p : Program) (s : Snapshot) :=
  ∀ format sep, Sized p.input.cells format sep → ∀ args,
    let value := render sep 0 [] (p.input.cells.map format)
    Ran (ops s format) s.record initial sep args (.normal value,initial) p.input.cells.length ∧
    match p.getter with
    | none => Expressed s format sep value
    | some n => n = 0 ∧
        Visits ((ops s format).adapt args) ⟨s.record.id,p.input.cells.length,sep⟩
          initial 0 [] (.normal value,initial) p.input.cells.length ∧
        ∀ counter, count 0 p.input.cells.length counter = counter

structure Visit (p : Program) (e : Element) (f : Factory) : Prop where
  selected : Lookup "toLocaleString" TypedLocale.standard (p.input.sample.request.layout e f)
    (p.input.sample.record e f).capacity
  execution : ∀ le, ∃ mem, TypedArrayIndex.Prepared p.input.sample e f le mem ∧
    Observed p (p.input.sample.snapshot e f le mem)

def Passed (p : Program) :=
  match p.getter with
  | none => Roster p.input.family (Visit p)
  | some n => n = 0 ∧ (∀ flags : Features, flags.direct = [Factory.passthrough]) ∧
      ∀ half, TypedArrayFamily.Visits (fun e => Installed e TypedLocale.methodKey ∧
        Visit p e .passthrough) (p.input.family.elements half)

theorem visit {p : Program} {e : Element} {f : Factory} {half : Bool} {flags : Features}
    (ok : verify p = true) (kind : e ∈ p.input.family.elements half)
    (maker : f ∈ factories .mutable flags) : Visit p e f := by
  obtain ⟨valid,test⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨source,limit⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨sample,types⟩ := Bool.and_eq_true_iff.mp source
  refine ⟨TypedLocale.lookup _ _,fun le => ?_⟩
  obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared (flags:=flags) (half:=half)
    (k:=e) (f:=f) sample kind maker le
  let s := p.input.sample.snapshot e f le mem
  have slots : Indexed s.record s.little s.bytes p.input.cells :=
    TypedJoin.indexed (of_decide_eq_true limit) ready
  refine ⟨mem,ready,fun format sep fits args =>
    ⟨returned ready.length slots types fits,?_⟩⟩
  cases testKind : p.getter with
  | none =>
    rw [testKind] at test
    exact expressed slots types (of_decide_eq_true test) fits
  | some n =>
    rw [testKind] at test
    have reads := avoided (args:=args) slots (of_decide_eq_true limit) types fits
    exact ⟨of_decide_eq_true test,(reads 0).1,fun k => (reads k).2⟩

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [Passed]
  cases kind : p.getter with
  | none => exact roster fun _ _ _ typed _ maker => visit ok typed maker
  | some n =>
    have test := (Bool.and_eq_true_iff.mp ok).2
    rw [kind] at test
    refine ⟨of_decide_eq_true test,Features.only_passthrough,fun half =>
      TypedArrayFamily.visits_iff.mpr fun e selected => ?_⟩
    exact ⟨installed e (by decide),visit (flags:=⟨false,false,false⟩) ok selected (.head _)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedLocaleFormat
