import Test262ArraySpliceWritesProxy
import ObjectArraySpeciesTrace

/-!
ArraySpeciesCreate is evaluated after the index conversions. Splice
first copies into the returned receiver, then explicitly assigns its
length, then mutates the source. This distinction is observable even
when both receivers initially have the correct lengths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySpliceWrites
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Id (source arrayProto arrayCtor root)
open ArrayThis.Read (eq3 returned bool)
open ArrayThis (checkedField checked_get)
open Assign (lengthKey indexKey)
open Assignments (ascii)

def edit : ArrayEdit.Ops State :=
  {IteratorMutate.edit with
    allocate := ArraySpecies.create creation
    create := fun h i j v =>
      Arrays.Forward.define branded api (indexKey j) (Arrays.Forward.fresh v) h i
    put := Arrays.Forward.set branded api}

def cut (h : Memory) (args : List V) : Option (ObjectId × Memory) := do
  guard (checkedField h source (key "splice") (.object spliceId))
  let (.normal (.object i),t) ← ArrayUpdate.invoke edit h ⟨.cut .splice,.object source,args⟩ 8 | none
  guard (!t.extra.bad)
  return (i,t)

def Spliced (h : Memory) (args : List V) (i : Nat) (t : Memory) :=
  Get IteratorCells.invoke h source (key "splice") (.object source)
    h.nodes.length (.normal (.object spliceId),h) ∧
  t.extra.bad = false ∧
  let request : ArrayEdit.Request := ⟨.splice,.object source,args⟩
  ∃ n x y measured first resized target, ∃ p : ArrayEdit.Plan,
    ArrayEdit.measure edit h source = some (.normal n,measured) ∧
    edit.base.convert measured request.start = some (.normal x,first) ∧
    ArrayEdit.remaining edit first request = some (.normal y,resized) ∧
    ArraySpecies.Creates creation resized source p.count (.normal i,target) ∧
    p = request.plan source i (ArraySearch.toLength n) x y ∧
    p.finalLength ≤ ArraySearch.limit ∧
    ArrayEdit.Steps edit target p.script ⟨.normal (),t,p.script⟩

theorem cut_ok {h t : Memory} {args : List V} {i : Nat}
    (ok : cut h args = some (i,t)) : Spliced h args i t := by
  obtain ⟨_,loaded,rest⟩ := unpack ok
  obtain ⟨⟨status,z⟩,ran,rest⟩ := unpack rest
  cases status with
  | normal v =>
    cases v with
    | object j =>
      obtain ⟨_,clean,done⟩ := unpack rest
      cases done
      obtain ⟨_,exec,_⟩ := ArrayUpdate.invoke_iff.mp ran
      obtain ⟨p,u,prepared,answer,steps,_⟩ := ArrayUpdate.success exec
      cases p with
      | cut p =>
        have name : i = p.target := Objects.Value.object.inj answer
        obtain ⟨id,_,n,x,y,a,b,c,d,box,size,first,second,made,plan,bound⟩ :=
          ArrayEdit.prepared (ArrayUpdate.cut_setup.mp prepared)
        cases box
        cases plan
        cases name
        exact ⟨checked_get (guarded loaded),by simpa only [Bool.not_eq_true'] using guarded clean,
          n,x,y,b,c,d,u,_,size,first,second,ArraySpecies.create_iff.mp made,rfl,bound,steps⟩
      | ends p =>
        rw [ArrayUpdate.prepare] at prepared
        obtain ⟨⟨t,_⟩,_,eq⟩ := Assign.map_some prepared
        cases t <;> cases eq
    | _ => cases rest
  | _ => cases rest

theorem startZero (i : ObjectId) :
    ((⟨.splice,.object source,[num 0]⟩ : ArrayEdit.Request).plan source i 2
      (.natural 0) (.natural 0)).script =
      [.copy source i 0 0,.copy source i 1 1,.resize i 2,.erase source 1,
        .erase source 0,.resize source 0] := rfl

theorem replaceLast (i : ObjectId) (x : Text) :
    ((⟨.splice,.object source,[num 2,num 1,.primitive (.text x)]⟩ : ArrayEdit.Request).plan source i 3
      (.natural 2) (.natural 1)).script =
      [.copy source i 2 0,.resize i 1,.put source 2 (.primitive (.text x)),.resize source 3] := rfl

end JsProof.Test262.ArraySpliceWrites
