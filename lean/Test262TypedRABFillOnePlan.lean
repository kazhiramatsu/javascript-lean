import Test262TypedRABFillOneRead
import Test262TypedRABFillEffect
import Test262TypedRABFillWrites

/-!
When both indices are absent, the old length supplies the end index.
Growing during conversion never extends this range. A shorter refreshed
length clips it. The rule is generic in the scalar and the operation heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABFillOne
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedRABFill (operations tracking Writes writeRange writes_iff)
open TypedArrays.Ranges (Request Runs Ops)
open TypedArrayWrite (Layout)
open IteratorResizeCallback (State Memory)
open IteratorSearch (Edit argument start update)
open Resizable (Block Resize resized)
open TypedArrays (Element View)
abbrev StoreState := TypedArrayWrite.State State
open TypedArrays.Ranges (checked)

theorem absent {S : Type} {ops : Ops S} {h t : Heap S} {n k : Nat} {d : Datum} {x : V}
    (initial : ops.check h = some n)
    (cast : ops.scalar h x = some (.normal d,t))
    (missing : ops.number t .undef = some (.normal .nan,t))
    (later : ops.check t = some k) :
    Runs ops h (.fill x .undef .undef) (.normal (.fill d 0 (min n k)),t) := by
  refine .valid initial (.normal cast (.normal missing (.normal (by rfl) ?_)))
  change checked ops t (fun m => .fill d (min n 0) (min n m)) = _
  rw [checked,later,Nat.min_zero]

def layout (le : Bool) : Layout := ⟨IteratorResize.owner,tracking.view .int8,le⟩
def state (b : Block) (h : Memory) : StoreState := ⟨.live b.size,b.data,h⟩
def initial (p : Program) : Block := ⟨p.initial,p.maximum,DataViews.zeros⟩
def grown (p : Program) := resized 0 (initial p) p.changed
def origin (p : Program) := state (initial p) start
def beforeWrite (p : Program) := state (grown p) (update start)
def edit (p : Program) : Edit := ⟨p.changed,.ofNat p.value⟩
def ops (p : Program) := operations tracking p.initial (edit p) false
def scalar (p : Program) : Datum := .number (.ofNat p.value)
def count (p : Program) := min p.initial p.changed
def request : Request := .fill (.object argument) .undef .undef

theorem measured (n : Nat) : tracking.length n = some n := by
  rw [IteratorResize.Region.length,ite_eq_left (show tracking.endPos ≤ n from Nat.zero_le _)]
  rfl

theorem prepared (p : Program) :
    Runs (ops p) start request (.normal (.fill (scalar p) 0 (count p)),update start) := by
  apply absent (n:=p.initial) (k:=p.changed)
  · exact measured _
  · rfl
  · rfl
  · exact measured _

theorem grows {p : Program} (growth : p.initial ≤ p.changed) :
    Runs (ops p) start request (.normal (.fill (scalar p) 0 p.initial),update start) := by
  have cap : count p = p.initial := Nat.min_eq_left growth
  rw [← cap]
  exact prepared p

theorem shortened {p : Program} (shrink : p.changed ≤ p.initial) :
    Runs (ops p) start request (.normal (.fill (scalar p) 0 p.changed),update start) := by
  have cap : count p = p.changed := Nat.min_eq_right shrink
  rw [← cap]
  exact prepared p
end JsProof.Test262.TypedRABFillOne
