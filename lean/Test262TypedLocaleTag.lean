import Test262TypedLocaleTagRead

/-!
Each receiver returns a freshly computed string through either the
locale method or its object result's ToString path. Compare that output
with an independent ordinary-array join using the separator derived
from two empty strings. The host need not use a particular punctuation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleTag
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
open TypedLocale (Site Hook Memory piece ops initial present)
open TypedLocaleFormat.Literal (tag1 tag2 ReadsSeparator MakesTags)
open TypedLocaleFormat.Read (separator)
open TypedLocale.Read (method hook variableArray build sample reset)
def expectTag (p : Hook) (h : Memory) (x : Datum) (tag : Text) : Option Memory := do
  let (.normal actual,t) ← piece p h x | none
  guard (actual = tag)
  return t

def Recorded (p : Program) (h : Memory) :=
  h.extra.error = none ∧ h.extra.calls = p.count ∧ h.extra.unexpected = false ∧
  h.extra.seen = p.input.cells.map Objects.Value.primitive ∧
  h.extra.atSite = [p.site,p.site]

instance (p : Program) (h : Memory) : Decidable (Recorded p h) := by unfold Recorded;infer_instance

def check (p : Program) :=
  match p.input.cells with
  | [x,y] =>
    decide (present x ∧ present y ∧ p.expected = [tag1,tag2] ∧ p.count = 2) &&
    match expectTag p.hook (initial p.hook) x tag1 with
    | some u =>
      match expectTag p.hook u y tag2 with
      | some t => decide (Recorded p t)
      | _ => false
    | _ => false
  | _ => false

def verify (p : Program) := p.input.sample.check && check p

variable {p : Program} {s : Snapshot} {h u t : Memory} {d : Datum} {tag : Text}

theorem tag_step (hit : expectTag p.hook h d tag = some t) :
    piece p.hook h d = some (.normal tag,t) := by
  obtain ⟨⟨reply,z⟩,call,done⟩ := unpack hit
  cases reply with
  | normal x =>
    obtain ⟨_,valid,last⟩ := unpack done
    rw [guard] at valid
    split at valid
    · rename_i eq
      cases last
      rw [eq] at call;exact call
    · cases valid
  | _ => cases done

structure Return (p : Program) (s : Snapshot) (t : Memory) : Prop where
  record : Recorded p t
  expected : p.expected = [tag1,tag2]
  calls : p.count = 2
  result : ∀ sep, Text.Representable sep →
    (render sep 0 [] p.expected).length ≤ 9007199254740991 →
    ReadsSeparator sep ∧ MakesTags sep ∧ ∀ args, Ran (ops p.hook s) s.record
      (initial p.hook) sep args (.normal (render sep 0 [] p.expected),t) p.count

theorem checked (ok : check p = true) (live : s.record.length = some p.input.cells.length)
    (slots : Indexed s.record s.little s.bytes p.input.cells) : ∃ t, Return p s t := by
  rw [check] at ok
  split at ok
  · rename_i x y shape
    obtain ⟨valid,run⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨left,right,expected,calls⟩ := of_decide_eq_true valid
    split at run
    · rename_i u first
      split at run
      · rename_i t second
        refine ⟨t,of_decide_eq_true run,expected,calls,fun sep representable fits => ?_⟩
        rw [expected] at fits
        refine ⟨TypedLocaleFormat.Literal.reads representable.2,
          TypedLocaleFormat.Literal.makes fits,fun args => ?_⟩
        rw [shape] at live slots
        rw [expected,calls]
        have source : ReadFrom s 0 [x,y] := TypedJoin.readFrom slots
        have picks : Picks ((ops p.hook s).adapt args) s.record.id
            (initial p.hook) 0 [tag1,tag2] t :=
          .more (t:=initial p.hook) (v:=.primitive x) (u:=u)
            (source 0 x rfl _ (initial p.hook))
            ((TypedLocale.element left p.hook s (initial p.hook) args).trans (tag_step first))
            (.more (t:=u) (v:=.primitive y) (u:=t) (source 1 y rfl _ u)
              ((TypedLocale.element right p.hook s u args).trans (tag_step second)) .done)
        exact from_pieces live picks fits
      · cases run
    · cases run
  · cases ok

structure Visit (p : Program) (e : Element) (f : Factory) : Prop where
  method : Lookup "toLocaleString" TypedLocale.standard (p.input.sample.request.layout e f)
    (p.input.sample.record e f).capacity
  run : ∀ le, ∃ mem t, TypedArrayIndex.Prepared p.input.sample e f le mem ∧
    Return p (p.input.sample.snapshot e f le mem) t

def Passed (p : Program) := Roster p.input.family (Visit p)

theorem length (ok : check p = true) : p.input.cells.length = 2 := by
  rw [check] at ok
  split at ok
  · rename_i shape;rw [shape];rfl
  · cases ok

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨sample,valid⟩ := Bool.and_eq_true_iff.mp ok
  refine roster fun flags half e kind f maker => ⟨TypedLocale.lookup _ _,fun le => ?_⟩
  obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared (flags:=flags) (half:=half)
    (k:=e) (f:=f) sample kind maker le
  have small : p.input.cells.length ≤ 10 := by rw [length valid];decide
  obtain ⟨t,done⟩ := checked (s:=p.input.sample.snapshot e f le mem) valid ready.length
    (TypedJoin.indexed small ready)
  exact ⟨mem,t,ready,done⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedLocaleTag
