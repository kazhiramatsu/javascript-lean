import Test262ArraySparseSpliceTraps

/-!
Extract a witness of the actual ArraySpeciesCreate after both conversions.
Keep the copy trace through the failing definition. Length writes and
mutating the source would occur strictly after this prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparseSplice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArrayReserve (Size)
open ArraySparseExit (State Memory src handler proxy invoke plain trapStart enforce)
open ArraySparseProxy (Trap mark)
open ArraySparseExit (functionId functionProto callId arrayProto ctor stopProto throwAt sees Reads seen)
open ArraySpecies (ctorKey speciesKey)

def args (amount : Number) : List V := [num 0,.primitive (.number amount)]
def request (amount : Number) : ArrayUpdate.Request :=
  ⟨.cut .splice,.object proxy,args amount⟩

def Prepared (n amount : Number) (h : Memory) (p : ArrayEdit.Plan) (t : Memory) : Prop :=
  let r : ArrayEdit.Request := ⟨.splice,.object proxy,args amount⟩
  ∃ a b c size first count,
    ArrayEdit.measure (edit n) h proxy = some (.normal size,a) ∧
    (edit n).base.convert a r.start = some (.normal first,b) ∧
    ArrayEdit.remaining (edit n) b r = some (.normal count,c) ∧
    ArraySpecies.Creates (creation n) c proxy p.count (.normal p.target,t) ∧
    p = r.plan proxy p.target (ArraySearch.toLength size) first count ∧
    p.finalLength ≤ ArraySearch.limit

variable {n amount : Number} {h a t : Memory} {p : ArrayEdit.Plan}

theorem prepared
    (ok : ArrayUpdate.prepare (edit n) h (request amount) = some (.normal (.cut p),t)) :
    Prepared n amount h p t := by
  have loaded := ArrayUpdate.cut_setup.mp ok
  obtain ⟨id,j,size,first,count,start,x,y,z,box,got,one,two,made,plan,bound⟩ :=
    ArrayEdit.prepared loaded
  cases box
  cases plan
  exact ⟨x,y,z,size,first,count,got,one,two,ArraySpecies.create_iff.mp made,rfl,bound⟩

def cut (n amount : Number) (h : Memory) : Option Memory := do
  let (.normal (.cut plan),a) ← ArrayUpdate.prepare (edit n) h (request amount) | none
  guard (decide (plan.count = ArraySearch.limit ∧ plan.target = resultProxy))
  let ⟨.throwValue error,t,seen⟩ ←
    ArrayEdit.perform (edit n) a (Objects.ArraySparseExit.copies plan 3) | none
  guard (decide (seen.length = 3))
  guard (ArraySparseExit.caught h error t)
  return t

def Stopped (n amount : Number) (h t : Memory) : Prop :=
  ∃ plan a error seen work,
    Prepared n amount h plan a ∧ plan.count = ArraySearch.limit ∧ plan.target = resultProxy ∧
    ArrayEdit.Steps (edit n) a (Objects.ArraySparseExit.copies plan 3) ⟨.throwValue error,t,seen⟩ ∧
    seen.length = 3 ∧ ArraySparseExit.Caught h error t ∧
    ArrayUpdate.Executes (edit n) h (request amount) (.throwValue error,t) work

theorem stopped (ok : cut n amount h = some t) : Stopped n amount h t := by
  obtain ⟨⟨status,x⟩,ready,tail⟩ := unpack ok
  cases status with
  | normal p =>
    cases p with
    | cut plan =>
      obtain ⟨_,test,rest⟩ := unpack tail
      obtain ⟨size,id⟩ := of_decide_eq_true (guarded test)
      obtain ⟨⟨out,z,seen⟩,ran,rest⟩ := unpack rest
      cases out with
      | throwValue e =>
        obtain ⟨_,len,rest⟩ := unpack rest
        obtain ⟨_,caught,eq⟩ := unpack rest
        cases eq
        have enough : 3 ≤ plan.count := by rw [size];decide
        obtain ⟨w,failure⟩ := Objects.ArraySparseExit.cut ready enough ran
        exact ⟨plan,x,e,seen,w,prepared ready,size,id,ArrayEdit.perform_iff.mp ran,
          of_decide_eq_true (guarded len),ArraySparseExit.identified (guarded caught),failure⟩
      | _ => cases rest
    | _ => cases tail
  | _ => cases tail

end JsProof.Test262.ArraySparseSplice
