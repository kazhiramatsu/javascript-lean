import Test262RegExpStatementRenderingPrint
import Test262RegExpRecompileDisplay
import ObjectLineage

/-! The inspected object carries the evaluated literal's actual
pattern and flags. All three comparisons consult the same receiver.
Only the final display text is parametrized by the renderer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpStatementRendering
open Objects
open Values (Text)
open RegExpContext (Literal)
open RegExpIterator (globalId functionPrototype)
open StringScripts (World State proto)
open StringFlags (Realm prototype)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpDisplay (Render Original)
open RegExpRecompile (displayId Machine Parsed ports ReadsFlags ReadsSource)

def getProto := displayId + 1

def initial : World :=
  let h := RegExpQuote.initial
  let rx := ((h.node prototype).getD {}).put (key "toString") (BoxedBrand.link displayId)
  let obj := ((h.node RegExpSource.objectCtor).getD {}).put
    (key "getPrototypeOf") (BoxedBrand.link getProto)
  let t := (h.setNode prototype rx).setNode RegExpSource.objectCtor obj
  {t with nodes := t.nodes ++ [proto functionPrototype,proto functionPrototype]}

theorem distinct : RegExpQuote.initial.nodes.length = displayId ∧
    RegExpQuote.evalId ≠ displayId ∧ initial.nodes.length = getProto + 1 := by decide

def path (name : String) (i : ObjectId) : List Lookup :=
  let v : Lookup := ⟨globalId,key name,.object i⟩
  [⟨globalId,key "Object",.object RegExpSource.objectCtor⟩,
   ⟨RegExpSource.objectCtor,key "getPrototypeOf",.object getProto⟩,v,
   RegExpModifier.ctorName,RegExpModifier.proto,v,v]

def slots (x : Original) (q : Literal) : Parsed := ⟨x.pattern,x.flags,.units q.rule⟩

def machine (h : World) (i : ObjectId) (x : Original) (q : Literal) : Machine :=
  ⟨h,fun j => if j = i then some (slots x q) else none⟩

def observe (name : String) (r : Realm) (i : ObjectId)
    (x : Original) (q : Literal) (flags : Text) :=
  let m := machine r.heap i x q
  (((resolve r.heap (path name i) && (RegExpRecompile.display i).check r.heap) && ports m i) && RegExpSource.native r.heap i) &&
    decide (RegExpRecompile.codes x = x.flags ∧ x.flags = flags ∧
      StringFlags.original r.scope i = some x.flags ∧ r.heap.node i = some StringFlags.literal)

structure Observed (name : String) (r : Realm) (i : ObjectId)
    (x : Original) (q : Literal) (flags : Text) : Prop where
  paths : Resolved r.heap (path name i)
  proto : ∀ realm : Boxing.Realm State,
    Lineage.objectGet realm r.heap (.object i) = some (.normal (.object prototype),r.heap)
  originalFlags : StringFlags.original r.scope i = some x.flags
  canonical : RegExpRecompile.codes x = x.flags
  isExpected : x.flags = flags
  accessor : ReadsFlags (machine r.heap i x q) i x
  source : ReadsSource (machine r.heap i x q) i x
  display : RegExpRecompile.Saw (machine r.heap i x q) i x .display

theorem observed (ok : observe name r i x q flags = true) : Observed name r i x q flags := by
  obtain ⟨checks,post⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨both,native⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨left,flagsChecked⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨names,method⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨codes,expected,slot,alive⟩ := of_decide_eq_true post
  have table : (machine r.heap i x q).slots i = some (slots x q) := ite_eq_left rfl
  have source : ReadsSource (machine r.heap i x q) i x :=
    RegExpRecompile.readsSource table native
  have read := RegExpRecompile.readsFlags x flagsChecked
  refine ⟨resolved names,?_,slot,codes,expected,read,source,.display (Lookup.read method) source read⟩
  intro realm
  rw [Lineage.object_agrees,Lineage.reflectGet]
  exact Lineage.direct_iff.mpr ⟨_,alive,rfl⟩

end JsProof.Test262.RegExpStatementRendering
