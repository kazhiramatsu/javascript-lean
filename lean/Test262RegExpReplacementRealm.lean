import Test262RegExpReplacementOrigin
import Test262RegExpTemplateCall
import Test262StringCallbackRealm
import ObjectDefineProperty

/-! A realm projection for fallback replacement. Preserve the
standard RegExp source and flags accessors, including the native
flag order. No Annex B method participates. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpReplacementRendering
open Objects
open Values (Text)
open PrimitiveHome (key)
open StringScripts (World proto)
open RegExpRecompile (displayId defineId Machine)
open RegExpIterator (functionPrototype symbolId)
open RegExpMatch (Lookup)
open RegExpTemplate (text)
open BoxedBrand (link)

def bindId := RegExpSource.initial.heap.nodes.length
def onceId := defineId + 1
def allId := onceId + 1

def method (all : Bool) : StringMethodLoan.Site :=
  if all then ⟨key "replaceAll",allId⟩ else ⟨key "replace",onceId⟩

def zero := Objects.Value.primitive (.number .posZero)
def named (s : String) : Object := proto functionPrototype
  [(Assign.lengthKey,.data zero false false true),
   (key "name",.data (text (Assignments.ascii s)) false false true)]

def install (h : World) (i : ObjectId) (k : Key) (d : Descriptor) : World :=
  h.setNode i (((h.node i).getD {}).put k d)

def initial : Machine :=
  let h := RegExpSource.initial.heap
  let h := install h StringFlags.prototype Conversion.toStringKey (link displayId)
  let h := install h RegExpSource.objectCtor (key "defineProperty") (link defineId)
  let h := install h symbolId (key "replace")
    (.data (.symbol (StringEdition.symbol .replace)) false false false)
  let h := install h functionPrototype (key "bind") (link bindId)
  let h := install h 13 (method false).key (link onceId)
  let h := install h 13 (method true).key (link allId)
  let fn := proto functionPrototype
  ⟨{h with nodes := h.nodes ++ [fn,named "toString",fn,fn,fn]},fun _ => none⟩

def binding : List Lookup := [⟨displayId,key "bind",.object bindId⟩,
  ⟨displayId,Assign.lengthKey,zero⟩,
  ⟨displayId,key "name",text (Assignments.ascii "toString")⟩]

def definePath : List Lookup := RegExpRecompile.definePath ++
  [⟨RegExpIterator.globalId,key "Symbol",.object symbolId⟩,
   ⟨symbolId,key "replace",.symbol (StringEdition.symbol .replace)⟩]

theorem pristine : RegExpMatch.Resolved initial.heap binding ∧
    RegExpMatch.Resolved initial.heap definePath ∧
    (RegExpRecompile.display StringFlags.prototype).Read initial.heap :=
  ⟨RegExpMatch.resolved rfl,RegExpMatch.resolved rfl,Lookup.read rfl⟩

def create (m : Machine) (x : RegExpSetSite.Literal) : Option (ObjectId × Machine) := do
  let (i,t) ← RegExpRecompile.allocate m false x
  if admits t i then return (i,t)
  none

def Created (m : Machine) (x : RegExpSetSite.Literal) (i : ObjectId) (t : Machine) :=
  RegExpRecompile.Allocated m false x i t ∧ Admits t i

theorem created (ok : create m x = some (i,t)) : Created m x i t := by
  obtain ⟨⟨_,_⟩,built,more⟩ := Assign.bind_some_iff.mp ok
  dsimp only at more
  split at more
  next yes => cases more;exact ⟨RegExpRecompile.allocated built,attested yes⟩
  next => cases more

theorem literal (ok : Created m x i t) :
    ∃ code, t.slots i = some ⟨x.pattern,x.flags,.units code⟩ ∧
      Pair ⟨x.pattern,x.flags⟩ ⟨code,x.flags⟩ := by
  obtain ⟨⟨_,⟨_,_,_,_,slot⟩,_,_⟩,⟨_,_,code,actual,pair⟩⟩ := ok
  rw [slot] at actual
  cases actual
  exact ⟨code,slot,pair⟩

end JsProof.Test262.RegExpReplacementRendering
