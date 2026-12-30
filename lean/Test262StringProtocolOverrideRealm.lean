import Test262StringProtocolOverrideScript

/-! One pristine realm. Extend the method tables without overwriting
the symbol keys used by the fallback RegExp. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringProtocolOverride
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpTemplate (text)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open Objects.Strings
open RegExpProtocol (Kind)
open StringMethodLoan (Site)
open StringCalls (origin)
open BoxedBrand (link)

def fn := proto functionPrototype
def base := RegExpProtocol.initial.nodes.length
def site (k : RegExpProtocol.Kind) : Site :=
  ⟨key (StringEdition.methodName (protocol k)),base + match k with
    | .matches => 0 | .search => 1 | .replace => 2 | .split => 3⟩

def joinSite : Site := ⟨key "join",base+4⟩

def install (o : Objects.Object) (k : RegExpProtocol.Kind) :=
  o.put (site k).key (link (site k).id)

def initial : World :=
  let h := RegExpProtocol.initial
  let s := (h.node origin).getD {}
  let s := install (install (install (install s .matches) .search) .replace) .split
  let a := ((h.node 1).getD {}).put joinSite.key (link joinSite.id)
  let u := (h.setNode origin s).setNode 1 a
  {u with nodes := u.nodes ++ [fn,fn,fn,fn,fn]}

def prototypePath : List Lookup := [
  binding "RegExp" (.object StringMatchIterator.ctor),
  ⟨StringMatchIterator.ctor,key "prototype",.object StringFlags.prototype⟩]

def path (k : RegExpProtocol.Kind) := prototypePath ++ k.name

theorem installed (k : RegExpProtocol.Kind) :
    Resolved initial (path k) ∧
    StringMethodLoan.Resolved (site k) initial (text []) initial ∧
    StringMethodLoan.Resolved joinSite initial (.object 1) initial ∧
    (Lookup.mk StringFlags.prototype k.key (.object k.index)).Read initial := by
  cases k <;> exact ⟨resolved rfl,StringMethodLoan.resolved rfl,
    StringMethodLoan.resolved rfl,StringMutation.read_iff.mp rfl⟩

def here (n : String) (i : ObjectId) := binding n (.object i)

def literal (h : World) (k : RegExpProtocol.Kind) :=
  let target := proto 0 [(k.key,.fresh (.object (h.nodes.length+1)))]
  {h with nodes := h.nodes ++ [target,fn]}

def setup (p : Program) : Option (ObjectId × World) := do
  let h ← declare initial p.names
  let t ← place h p.counter (number 0)
  guard (resolve t p.kind.name)
  let i := t.nodes.length
  return (i,← place (literal t p.kind) p.target (.object i))

def Ready (p : Program) (i : ObjectId) (u : World) :=
  ∃ h t, (∀ mode, Declared mode initial p.names h) ∧
    Placed h p.counter (number 0) t ∧ Resolved t p.kind.name ∧
    t.nodes.length = i ∧ Placed (literal t p.kind) p.target (.object i) u

theorem ready (ok : setup p = some (i,u)) : Ready p i u := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
  obtain ⟨_,g,j⟩ := Assign.bind_some_iff.mp f
  cases j
  exact ⟨_,_,declared a,placed c,resolved (GeneratorMeta.guarded e),rfl,placed g⟩

end JsProof.Test262.StringProtocolOverride
