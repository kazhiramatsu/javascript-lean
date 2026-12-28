import Test262IteratorLocateProbe

/-!
ECMA-262 2025 §23.1.3.18. A default separator reads as comma. The
exact result includes an ordered list of converted strings from the
same view. A zero-length observation therefore yields the empty string.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorLocate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory Plan initial emitted)
open IteratorStable (Setup Rule Write Mutation Action Engine)
open ArraySearch (Method)
open KeyedTable.Read (take text word datum Reader)
open IteratorResize.Read (nat name)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (cells)

def formatOps (r : Region) (s : Buffer) (big : Bool) : ArrayJoin.Ops State :=
  ⟨ops r s big,fun h x => do return (.normal (← render x),h)⟩

def join (r : Region) (s : Buffer) (big : Bool) (expected : Text) : Bool :=
  match ArrayJoin.invoke (formatOps r s big) initial (.object owner) .undef 8 with
  | some (.normal actual,_) => decide (actual = expected)
  | _ => false

variable {r : Region} {s : Buffer} {big : Bool} {expected : Text}

theorem length_held (r : Region) (small : s.size ≤ 8) (big : Bool) :
    ArrayJoin.prepare (formatOps r s big) initial (.object owner) .undef =
      some (.normal ⟨owner,cells r s,[44]⟩,initial) := by
  have cap := Nat.le_trans (Nat.le_trans (bound r s) small)
    (show 8 ≤ ArraySearch.limit from by decide)
  have measured : ArrayJoin.measure (formatOps r s big) initial owner =
      some (.normal (cells r s),initial) := by
    change some (Objects.Completion.normal (ArraySearch.toLength (ArraySearch.truncate (.ofNat (cells r s)))),
      initial) = _
    rw [ArraySearch.length_nat cap]
  rw [ArrayJoin.before_separator (i:=owner) rfl measured]
  rfl

structure Joined (r : Region) (s : Buffer) (big : Bool) (expected : Text) : Prop where
  execution : ∃ h parts,
    ArrayJoin.Executes (formatOps r s big) initial (.object owner) .undef
        (.normal expected,h) (cells r s) ∧
    ArrayJoin.Picks (formatOps r s big) owner initial 0 parts h ∧
    parts.length = cells r s ∧ expected = ArrayJoin.render [44] 0 [] parts

theorem joined (small : s.size ≤ 8) (ok : join r s big expected = true) :
    Joined r s big expected := by
  rw [join] at ok
  cases run : ArrayJoin.invoke (formatOps r s big) initial (.object owner) .undef 8 with
  | none => rw [run] at ok;cases ok
  | some z =>
    obtain ⟨answer,h⟩ := z
    rw [run] at ok
    cases answer with
    | typeError | throwValue => cases ok
    | normal v =>
      obtain ⟨steps,ran,_⟩ := ArrayJoin.invoke_iff.mp run
      obtain ⟨p,t,parts,prep,reads,count,eq,text⟩ := ArrayJoin.normal_result ran
      rw [length_held _ small] at prep
      cases prep
      change decide (v = expected) = true at ok
      cases of_decide_eq_true ok
      rw [eq] at ran
      exact ⟨_,_,ran,reads,count,text⟩

theorem empty_text (ok : Joined r s big expected) (empty : cells r s = 0) : expected = [] := by
  obtain ⟨h,parts,_,_,count,equal⟩ := ok.execution
  have nil := List.length_eq_zero_iff.mp (count.trans empty)
  rw [equal,nil];rfl
end JsProof.Test262.IteratorLocate
