import Test262RegExpTextCollectSpecies

/-! Both operands are fresh map results. Resolve the inherited concat
and run the actual two segment operations. Each new index was created
on the target before the final strict length assignment. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextCollect
open Objects
open Objects.Iteration
open StringScripts (World State)

def finish (h : World) (i : ObjectId) (k : Key) (v : Objects.Value) :
    Option (Outcome State Unit) := do
  let obj ← h.node i
  let (n,true) ← Arrays.lengthOf obj | none
  guard (k = Assign.lengthKey ∧ v = ArrayCallback.indexValue n)
  ArrayFrom.arrayLength h i n

theorem finished (ok : finish h i k v = some out) :
    ∃ o n, h.node i = some o ∧ Arrays.lengthOf o = some (n,true) ∧
      k = Assign.lengthKey ∧ v = ArrayCallback.indexValue n ∧ ArrayFrom.arrayLength h i n = some out := by
  obtain ⟨obj,found,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨n,w⟩,length,tail⟩ := Assign.bind_some_iff.mp tail
  cases w with
  | false => cases tail
  | true =>
    obtain ⟨_,good,last⟩ := Assign.bind_some_iff.mp tail
    unfold guard at good
    split at good
    next yes => exact ⟨obj,n,found,length,yes.1,yes.2,last⟩
    next => cases good

def concatOps (i j : ObjectId) : ArrayConcat.Ops State :=
  let edit : ArrayEdit.Ops State :=
    ⟨searchOps,ArraySpecies.create (species [i,j]),ArrayFrom.arrayDefine,finish,fun _ _ _ => none⟩
  ⟨⟨edit,fresh,fun h => (.undef,h)⟩,Symbols.Constant.isConcatSpreadable.id,brand [i,j]⟩

def concat (budget : Nat) (i j : ObjectId) (h : World) : Option (ObjectId × World) := do
  if (concatSite i).check h then
    let (.normal (.object k),t) ←
      ArrayConcat.invoke (concatOps i j) h (.object i) [.object j] budget | none
    guard (k = h.nodes.length)
    return (k,t)
  else none

def Concatenated (i j : ObjectId) (h : World) (k : ObjectId) (t : World) :=
  (concatSite i).Read h ∧ k = h.nodes.length ∧ h.node k = none ∧
    ∃ work, ArrayConcat.Executes (concatOps i j) h (.object i) [.object j] (.normal (.object k),t) work

theorem concatenated (ok : concat n i j h = some (k,t)) : Concatenated i j h k t := by
  unfold concat at ok
  split at ok
  next found =>
    obtain ⟨out,hit,last⟩ := Assign.bind_some_iff.mp ok
    split at last
    next target s =>
      obtain ⟨_,test,done⟩ := Assign.bind_some_iff.mp last
      cases done
      obtain ⟨work,run,_⟩ := ArrayConcat.invoke_iff.mp hit
      unfold guard at test
      split at test
      next valid =>
        refine ⟨(concatSite i).read found,valid,?_,work,run⟩
        rw [valid];exact h.allocate_fresh {}
      next => cases test
    next => cases last
  next => cases ok

end JsProof.Test262.RegExpTextCollect
