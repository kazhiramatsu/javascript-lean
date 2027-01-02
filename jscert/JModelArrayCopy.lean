import JModelArrayCopyTrace
import JModelSeries

/-!
Copying methods preserve the original profile boundaries. The second
receiver is installed after the first call on its actual output heap.
Reading its own constructor would throw in that same prepared heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CopyTrace
open Test262 Test262.ArrayCopy
open GeneratorMeta (key)
open IteratorCells (Memory plain literal Elements)
open IteratorCells.Id (source expected arrayCtor arrayProto repeated)
open ArrayThis (methodId)
variable {xs ys : Elements} {a b : ArrayCopy.Call} {i : Objects.ObjectId} {h t : Memory}

def Before (xs : Elements) (a : ArrayCopy.Call) (i : Objects.ObjectId) (t : Memory) :=
  (∃ h, prepare (original xs a) = some h ∧
    Objects.Get IteratorCells.invoke h source (key a.method.text) (.object source) h.nodes.length
      (.normal (.object methodId),h) ∧ Output (range .plain inactive) h a (.object source) i t) ∧
  ∃ o, t.node i = some o ∧ o.prototype = some arrayProto ∧
    Objects.Get IteratorCells.invoke t arrayCtor (key "prototype") (.object arrayCtor) t.nodes.length
      (.normal (.object arrayProto),t)

theorem before_iff : Before xs a i t ↔ First xs a i t := by
  constructor
  · rintro ⟨⟨h,start,get,out⟩,proto⟩
    exact ⟨⟨h,start,get,output_iff.mp out⟩,proto⟩
  · rintro ⟨⟨h,start,get,out⟩,proto⟩
    exact ⟨⟨h,start,get,output_iff.mpr out⟩,proto⟩

theorem installed (ok : Before xs a i t) :
    ∃ u h, Objects.Set IteratorCells.invoke (original xs a) source ctor
        (.object expected) (.object source) (original xs a).nodes.length (.normal true,u) ∧
      Objects.Get IteratorCells.invoke u source ctor (.object source) u.nodes.length
        (.normal (.object expected),u) ∧
      Objects.Set IteratorCells.invoke u expected address (.object speciesId) (.object expected)
        u.nodes.length (.normal true,h) ∧
      Objects.Get IteratorCells.invoke h expected address (.object expected) h.nodes.length
        (.normal (.object speciesId),h) ∧ Output (range .plain inactive) h a (.object source) i t := by
  obtain ⟨h,start,_,out⟩ := ok.1
  obtain ⟨u,setCtor,getCtor,setSpecies,getSpecies⟩ := prepared start
  exact ⟨u,h,setCtor,getCtor,setSpecies,getSpecies,out⟩

def After (h : Memory) (ys : Elements) (b : ArrayCopy.Call) (i : Objects.ObjectId) (t : Memory) :=
  let id := h.nodes.length
  let m := range .plain (barrier id (id+1))
  ∃ u o, install h ys = some u ∧ u.node id = some o ∧
    o.own ctor = some (.accessor (some (id+1)) none false false) ∧
    m.edit.base.get u id ctor = some (raise testProto u) ∧
    Objects.Get IteratorCells.invoke u id (key b.method.text) (.object id) u.nodes.length
      (.normal (.object methodId),u) ∧ Output m u b (.object id) i t

theorem after_iff : After h ys b i t ↔ Second h ys b i t := by
  constructor
  · rintro ⟨u,_,start,_,_,_,get,out⟩
    exact ⟨u,start,get,output_iff.mp out⟩
  · rintro ⟨u,start,get,out⟩
    obtain ⟨o,node,descriptor,fail⟩ := installed_throw start
    exact ⟨u,o,start,node,descriptor,fail,get,output_iff.mpr out⟩

def Width (c : ArrayCopy.Sized) :=
  resolved c.call.method c.realm = true ∧ ∃ i t,
    Output (range c.width.kind inactive) c.realm c.call (.object source) i t ∧ Checked t i c.want

def Refused (p : Values.Datum × ArrayCopy.Call) :=
  let h := initial p.2.method plain plain plain
  resolved p.2.method h = true ∧ ∃ t,
    Invoke (range .plain inactive) h p.2.method (.primitive p.1) p.2.values (.typeError,t)
      ∧ t.extra.bad = false

def Seen : ArrayCopy.Program → Prop
  | .nullish xs => xs ≠ [] ∧ ∀ p ∈ xs, Refused p
  | .species xs a ys b => ∃ i u j v, Before xs a i u ∧ After u ys b j v
  | .width xs => xs ≠ [] ∧ ∀ p ∈ xs, Width p
  | .abrupt xs d =>
    let h := initial .replaced (literal xs) plain plain
    method .replaced h source = true ∧ ∃ e t,
      Invoke (range .raises inactive) h .replaced (.object source)
          [.object repeated,.primitive d] (.throwValue e,t) ∧
        t.extra.bad = false ∧ ArrayPrepare.freshError t e userProto = true

theorem seen_iff {p} : Seen p ↔ p.Passed := by
  cases p with
  | nullish =>
    exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      and_congr_right fun _ => exists_congr fun _ => and_congr invoke_iff Iff.rfl
  | species =>
    exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => and_congr before_iff after_iff
  | width =>
    exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr output_iff checked_iff
  | abrupt =>
    exact and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr invoke_iff Iff.rfl

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode helper : Bool} {src : String} :
    Pass helper mode src ↔ Accepted sys s lexAll parse mode src
      (fun p => p.helper = helper ∧ Seen p) :=
  Series.file fun _ => and_congr_right fun _ => seen_iff.symm

end JsProof.JSCert.Registered.CopyTrace
