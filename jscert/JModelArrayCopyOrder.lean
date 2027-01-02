import JModelArrayActions
import JModelArrayCopyTrace
import Test262ArrayCopyOrder

/-!
An order assertion reads the log on the actual final heap of its own
copy. Splitting a path at a dense copy identifies the input read, getter
effects (if an accessor is found), creation and remaining actions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CopyOrder
open Test262 Test262.ArrayCopyOrder
open IteratorCells (Memory Elements)
open IteratorCells.Id (source control)
open ArrayActions (Move)
open Objects.Assign (indexKey)
variable {c : ArrayCopyOrder.Case} {h t : Memory} {i : Objects.ObjectId}

def Detailed (h : Memory) (id : Objects.ObjectId) : Option Elements → Prop
  | none => True
  | some xs => CopyTrace.Checked h id xs

theorem detailed_iff {x} : Detailed h i x ↔ seen h i x = true := by
  cases x with
  | none => exact ⟨fun _ => rfl,fun _ => True.intro⟩
  | some => exact CopyTrace.checked_iff

def Finished (c : ArrayCopyOrder.Case) (t : Memory) :=
  ∃ a i, c.setup = some a ∧ available c a.heap = true ∧
    CopyTrace.Output a.ops a.heap c.call (.object source) i t ∧
    Detailed t i c.result ∧ Detailed t control c.order ∧
    ∀ m, c.call.method.range = some m → ∃ p u,
      RangeWalk.Ready a.ops a.heap ⟨m,.object source,c.call.values⟩ p u ∧
      p.answer = .object i ∧ Series.Path (Move a.ops) u p.script t ∧
      p.script.length ≤ 16

theorem finished_iff : Finished c t ↔ Complete c t := by
  constructor
  · rintro ⟨a,i,setup,got,out,result,log,_⟩
    exact ⟨a,i,setup,got,CopyTrace.output_iff.mp out,detailed_iff.mp result,detailed_iff.mp log⟩
  · rintro ⟨a,i,setup,got,run,result,log⟩
    have out := CopyTrace.output_iff.mpr run
    refine ⟨a,i,setup,got,out,detailed_iff.mpr result,detailed_iff.mpr log,?_⟩
    intro m method
    obtain ⟨p,u,ready,id,steps,bound⟩ := CopyTrace.schedule out method
    exact ⟨p,u,ready,id,ArrayActions.range_iff.mp steps,bound⟩

theorem dense {a : ArrayCopyOrder.Frame} {xs ys k j}
    (ok : Series.Path (Move a.ops) h (xs ++ .dense source i k j :: ys) t) :
    ∃ before x read next, Series.Path (Move a.ops) h xs before ∧
      Objects.Get (calls a.table) before source (indexKey k) (.object source)
        before.nodes.length (.normal x,read) ∧
      (∀ owner id setter e f, Objects.Search before source (indexKey k) before.nodes.length
          (some ⟨owner,.accessor (some id) setter e f⟩) →
        ∃ code, select id a.table = some code ∧ Getter.Returned a.table before x read code) ∧
      a.ops.edit.create read i j x = some (.normal (),next) ∧
      Series.Path (Move a.ops) next ys t := by
  obtain ⟨before,next,pre,hit,post⟩ := ArrayActions.occurrence.mp ok
  obtain ⟨x,read,load,create⟩ := ArrayActions.dense hit
  have get : Objects.Get (calls a.table) before source (indexKey k) (.object source)
      before.nodes.length (.normal x,read) := Objects.get_iff.mpr load
  refine ⟨before,x,read,next,pre,get,?_,create,post⟩
  intro owner id setter e f search
  exact entered (Objects.Get.deterministic ⟨_,search,.getter⟩ get)

def Seen : ArrayCopyOrder.Program → Prop
  | .one e => ∃ t, Finished e t
  | .series e f => (∃ t, Finished e t) ∧ ∃ u, Finished f u

theorem seen_iff {p} : Seen p ↔ Passed p := by
  cases p with
  | one => exact exists_congr fun _ => finished_iff
  | series => exact and_congr (exists_congr fun _ => finished_iff) (exists_congr fun _ => finished_iff)

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Bool} {src : String} :
    Pass mode src ↔ Accepted sys s lexAll parse mode src Seen :=
  Series.file fun _ => seen_iff.symm

end JsProof.JSCert.Registered.CopyOrder
