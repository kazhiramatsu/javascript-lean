import Test262UsingNameForm
import Test262UsingOrderStart

/-!
The Function constructor, Function.prototype and the generator function prototype are distinct. Assignment to Function.prototype goes through ordinary Set and its captured closure is inherited by all nonclass declarations here. Static methods are installed directly as nonenumerable data properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingName
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open ResourceStack (load calls marker gate)

def base := 1
def genProto (k : Family) := (ResourceEffect.realm k).nodes.length
def functionCtor (k : Family) := genProto k + 1

def initial (k : Family) : Frame :=
  let h := ResourceEffect.realm k
  let (_,h) := h.allocate {prototype:=some base}
  let (id,h) := h.allocate (ResourceStack.ctor base)
  let g := (h.node 2).getD {}
  let h := h.setNode 2 (g.put (key "Function") (ResourceStack.native id))
  let proto : Object := {prototype:=some 0, properties:=[
    (key "length",.data (num 0) false false true),(key "name",.data (str "") false false true)]}
  ⟨{family:=k,scope:=2},h.setNode base proto⟩

def methodKey (k : Family) : Key := .symbol (marker k)

def symbol (f : Frame) (k : Family) : Option Unit := do
  let a := f.env.family
  guard (load a f.heap 2 "Symbol" = some (.object 19))
  guard (load a f.heap 19 (ResourceStack.disposeSymbol k) = some (.symbol (marker k)))

def hook (a : Bool) : ResourceEffect.Code := ⟨a,.result .undef⟩

def extend (f : Frame) : Option Frame := do
  let k := f.env.family
  guard (load k f.heap 2 "Function" = some (.object (functionCtor k)))
  guard (load k f.heap (functionCtor k) "prototype" = some (.object base))
  symbol f .sync
  let (id,t) := ResourceEffect.addClosure f (hook false)
  let result ← Objects.set (calls k) t.heap base (methodKey .sync)
    (.object id) (.object base) t.heap.nodes.length
  let .normal true := result.1 | none
  return {t with heap:=result.2}

def Extended (f u : Frame) : Prop :=
  let k := f.env.family
  let (id,t) := ResourceEffect.addClosure f (hook false)
  ResourceStack.Reads k f.heap 2 "Function" (.object (functionCtor k)) ∧
  ResourceStack.Reads k f.heap (functionCtor k) "prototype" (.object base) ∧
  symbol f .sync = some () ∧
  Objects.Set (calls k) t.heap base (methodKey .sync) (.object id) (.object base)
    t.heap.nodes.length (.normal true,u.heap) ∧ u.env = t.env

theorem extended {f u} (ok : extend f = some u) : Extended f u := by
  obtain ⟨_,ctor,rest⟩ := unpack ok
  obtain ⟨_,proto,rest⟩ := unpack rest
  obtain ⟨⟨⟩,sym,rest⟩ := unpack rest
  obtain ⟨⟨ans,h⟩,set,last⟩ := unpack rest
  cases ans with
  | normal b =>
    cases b <;> cases last
    exact ⟨ResourceStack.load_iff.mp (gate.mp ctor),ResourceStack.load_iff.mp (gate.mp proto),
      sym,Objects.set_iff.mpr set,rfl⟩
  | _ => cases last

def provision (p : Program) : Option Frame :=
  let f := initial (UsingOrder.hint p.async)
  if p.form = .classes then some f else extend f

def prepare (p : Program) : Option Frame := do
  let t ← provision p
  if p.async then return {t with heap:=(ResourcePromise.fresh 11 t.heap).2}
  return t

def Prepared (p : Program) (z : Frame) : Prop :=
  let f := initial (UsingOrder.hint p.async)
  ∃ t, (if p.form = .classes then f = t else Extended f t) ∧
    z = if p.async then {t with heap:=(ResourcePromise.fresh 11 t.heap).2} else t

theorem prepared {p z} (ok : prepare p = some z) : Prepared p z := by
  obtain ⟨t,setup,last⟩ := unpack ok
  refine ⟨t,?_,?_⟩
  · rw [provision] at setup
    dsimp only at setup
    by_cases eq : p.form = .classes
    · rw [ite_eq_left eq] at setup ⊢;exact Option.some.inj setup
    · rw [ite_eq_right eq] at setup ⊢;exact extended setup
  · cases h : p.async <;> rw [h] at last <;> cases last <;> rfl

def staticMethod (f : Frame) (id : ObjectId) (name : Key) (async : Bool) : Option Frame := do
  let o ← f.heap.node id
  let (fn,t) := ResourceEffect.addClosure f (hook async)
  let d := Descriptor.data (.object fn) true false true
  guard (o.own name = none ∨ (o.own name).any Descriptor.configurable)
  return {t with heap:=t.heap.setNode id (o.put name d)}

theorem installed {f id name async u} (ok : staticMethod f id name async = some u) :
    let (fn,t) := ResourceEffect.addClosure f (hook async)
    u.env = t.env ∧ ∃ o, u.heap.node id = some o ∧
      o.own name = some (.data (.object fn) true false true) := by
  obtain ⟨o,node,rest⟩ := unpack ok
  obtain ⟨_,_,last⟩ := unpack rest
  cases last
  let fn := (ResourceEffect.addClosure f (hook async)).1
  let t := (ResourceEffect.addClosure f (hook async)).2
  have survives : t.heap.node id = some o := Heap.allocate_preserves node _
  exact ⟨rfl,_,Heap.node_setNode survives _,Object.own_put ..⟩

end JsProof.Test262.UsingName
