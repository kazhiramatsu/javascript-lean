import Test262TypedRABProbeSingleRun
import ObjectTypedRegionLaws

/-!
The helper's maximum may be one element. A direct script can set a
larger independent capacity. Only current capacity participates in
indexed reads. Allocation and the resize retain the source maximum.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABProbe
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayResize (format)
open Resizable (Block)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory emitted concrete)
open IteratorSearch (Case Edit Assertion entry start update argument)
open ArraySearch (Method Trail)
open KeyedTable.Read (take word datum Reader number)
open IteratorResize.Read (nat name)
open TypedArrays.Search (Input Backing Invoked Matched)

namespace Single

open TypedGetter (Returned)
open TypedArrayBrands (number)
open TypedArrayFamily (Family Visits)
open TypedArrays.Region (Input Constructed)
open TypedRABCallback (validated)

def Program.make (p : Program) (e : Element) : TypedArrays.Region.Input Unit :=
  ⟨e,0,false,fun h => (.ok (p.offset*e.bytes),h),none,fun _ => .live (p.size*e.bytes)⟩

structure Complete (p : Program) (le : Bool) (e : Element) : Prop where
  capacity : p.size*e.bytes ≤ p.maximum*e.bytes
  built : Constructed (p.make e) owner () (.ok (p.region.record e (p.block e)),())
  before : Returned (p.layout e) (.live (p.block e).size) .length (number p.count)
  lookup : dispatch .includes p.region e (p.block e)
  accepted : validated (p.region.record e (p.block e)) = .normal (p.region.record e (p.block e))
  captured : (p.region.record e (p.block e)).length = some p.count
  converted : Conversion.Exotic.Converts p.edit.methods Symbols.Constant.toPrimitive.id start
    (some .number) (.object argument) (.normal (.primitive (.number p.position)),update start)
  shrunk : Resizable.Resize 0 (p.block e) 0 true (true,p.current e (update start))
  invisible : ∀ k, (p.input e le).read (update start) k = none
  result : Invoked (p.backing e) (p.input e le) start
    (.normal (.primitive (.flag p.answer)),update start)
  after : Returned (p.layout e) (.live (p.current e (update start)).size) .length (number p.final)

theorem complete {p : Program} (ok : verify p = true) (le : Bool) (e : Element) : Complete p le e := by
  obtain ⟨small,cap,_,len,live,result,zero⟩ := of_decide_eq_true ok
  have bound := IteratorResize.room len
  have offset : p.offset ≤ p.size := Nat.le_trans (Nat.le_add_right ..) bound
  have count : p.count ≤ 8 := Nat.le_trans (Nat.le_trans (Nat.le_add_left ..) bound) small
  have length : (p.region.record e (p.block e)).length = some p.count :=
    by
      have measured := IteratorResize.measured (r:=p.region) (IteratorStable.empty_image e le small)
      have sized : p.region.length (IteratorStable.empty p.size).size = some p.count := len
      exact measured.trans sized
  refine ⟨Nat.mul_le_mul_right _ cap,?_,getter (by rw [length];rfl),
    dispatched ..,TypedSpeciesDefault.valid_result length,length,
    IteratorSearch.valueOf _,?_,gone p e le,?_,getter ((vanished p e le).trans zero.symm)⟩
  · exact .aligned (start:=p.offset*e.bytes) rfl (Nat.mul_mod_left _ _)
      (.omitted rfl (.success rfl (.auto rfl (Nat.mul_le_mul_right _ offset))))
  · have fit : 0*e.bytes ≤ (p.block e).maximum := by rw [Nat.zero_mul];exact Nat.zero_le _
    have change := Resizable.Resize.transferred (id:=0) fit
    rw [Nat.zero_mul] at change
    exact change
  · obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt live)
    have m := matched count le e
    rw [Program.window,eq] at m
    rw [← result]
    unfold Program.expected Program.window
    rw [eq]
    refine Invoked.searched (n:=k) ?_ (coerced p.edit) m
    exact length.trans (congrArg some eq)

def Passed (p : Program) : Prop :=
  if p.helper then ∀ flags : TypedArrayFamily.Features, ∀ enabled le,
    flags.direct = [.passthrough] ∧ Visits (Complete p le) (Family.numeric.elements enabled)
  else ∀ le, Complete p le .int8

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [Passed]
  split
  · intro flags enabled le
    exact ⟨flags.only_passthrough,TypedArrayFamily.visits_iff.mpr (fun e _ => complete ok le e)⟩
  · intro le
    exact complete ok le .int8

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩


end Single
end JsProof.Test262.TypedRABProbe
