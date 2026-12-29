import Test262TypedSetOffsetSyntax
import Test262TypedSetOffsetTransfer

/-!
Set up the saved typed source only once per helper invocation.
Fresh destination rows always retain the same source bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout target targetId)
open KeyedTable.Read (Reader take text datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family binding same finish)
open TypedSetStore (Hooks State Memory)
open TypedArrays.Transfer (Context End Ops Runs rawOps rawCopy remote)
open TypedSetStore (Concrete Representative image)
open DataViews (Bytes)
open TypedSetTables (Entry Source)

def stored (xs : Column) := Source.fixed .factory .selected xs

def Supply.valid (k : Family) : Supply → Bool
  | .fixed xs =>
    (stored xs).support .mutable && (k.elements true).all (fun e => Source.ready e (stored xs))
  | _ => true

def Supply.ready (e : Element) (f : Factory) (le : Bool) (h : Bytes) : Supply → Prop
  | .fixed xs => (stored xs).Prepared e f le h ∧ (stored xs).ready e = true
  | _ => True

variable {k : Family} {e : Element} {f : Factory} {flags : Features}
  {half le : Bool} {s : Supply} {h : Bytes} {r : Row} {xs : Column}

theorem each {p : Element → Bool} (ok : (k.elements true).all p = true)
    (seen : e ∈ k.elements half) : p e = true :=
  (checked_all _ _).mp ok _ ((k.admitted e true).mpr ⟨((k.admitted e half).mp seen).1,.inl rfl⟩)

theorem prepared (ok : s.valid k = true) (seen : e ∈ k.elements half)
    (chosen : f ∈ factories .mutable flags) (le : Bool) :
    ∃ h, s.ready e f le h := by
  cases s with
  | fixed xs =>
    rw [Supply.valid,Bool.and_eq_true] at ok
    have cells := each ok.2 seen
    obtain ⟨src,made⟩ := TypedSetTables.acquire (flags:=flags) (policy:=.mutable) (f:=f)
      ok.1 cells chosen le
    exact ⟨src,made,cells⟩
  | _ => exact ⟨DataViews.zeros,trivial⟩

def Row.entry (r : Row) (i : Nat) : Entry := ⟨.factory,r.initial,0,i,r.expected⟩

def Row.typed (r : Row) (k : Family) (xs : Column) :=
  r.offset.index.any fun i =>
    (r.entry i).support .mutable (stored xs) && (k.elements true).all (r.entry i).ready

structure Written (r : Row) (xs : Column) (e : Element) (f : Factory) (le : Bool)
    (src : Bytes) : Prop where
  ran : ∃ i dst last,
    let entry := r.entry i
    let s := stored xs
    r.offset.index = some i ∧
    TypedSetTables.Completed s entry e f le src dst last ∧
    Actual r.offset (entry.source s e f) (entry.target e f) i (s.pair src dst) last

theorem written (ok : r.typed k xs = true)
    (made : Supply.ready e f le h (.fixed xs)) (seen : e ∈ k.elements half)
    (chosen : f ∈ factories .mutable flags) : Written r xs e f le h := by
  rw [Row.typed] at ok
  cases ind : r.offset.index with
  | none => rw [ind] at ok;cases ok
  | some i =>
    rw [ind] at ok
    change ((r.entry i).support .mutable (stored xs) && (k.elements true).all (r.entry i).ready) = true at ok
    obtain ⟨base,exactCells⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨dst,last,did⟩ := TypedSetTables.completed (flags:=flags) made.1 made.2
      base (each exactCells seen) chosen
    exact ⟨i,dst,last,ind,did,transfer did ind⟩
end JsProof.Test262.TypedSetOffset
