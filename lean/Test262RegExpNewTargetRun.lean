import Test262RegExpNewTargetOrder

/-! Check the observable result and record which source and flags
were installed. The original receiver's slots survive unchanged. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpNewTarget
open Objects
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open StringScripts (World State proto getter)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor)
open PrimitiveHome (key)
open RegExpTemplate (text)
open RegExpSymbolCall (binding)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (declare declared flagValue)
open RegExpRecompile (Machine runtime Parsed)
open BoxedBrand (link)

def Stored (p : Program) (x : Site) (i : ObjectId) (m : Machine) :=
  i ≠ x.old ∧ m.slots x.old = some ⟨p.source,x.rule.flags,.units x.rule.rule⟩ ∧
    ∃ q, m.slots i = some ⟨p.source,p.flagText,q⟩

theorem stored (ok : Invoked p x h i m) : Stored p x i m := by
  obtain ⟨_,_,_,_,t,_,vacant,_,done⟩ := ok
  cases done with
  | valid _ written =>
    obtain ⟨here,other⟩ := written.committed
    obtain ⟨tag,u,_,eq⟩ := written
    have id : i = (allocate t).1 := by
      cases tag with
      | normal b => cases b <;> cases eq;rfl
      | typeError | throwValue => cases eq
    have same : x.slots p x.old = some ⟨p.source,x.rule.flags,.units x.rule.rule⟩ := by
      rw [Site.slots,ite_eq_left rfl]
    have ne : i ≠ x.old := by
      intro bad
      rw [← id,bad,same] at vacant
      cases vacant
    rw [id] at ne ⊢
    exact ⟨ne,(other _ (Ne.symm ne)).trans same,_,here⟩

def looked (p : Program) (i : ObjectId) := objectPath ++ [binding p.output (.object i)]
def finalPath (p : Program) := protoPath ++ [binding p.signal (flagValue p.after)]

def observe (p : Program) (i : ObjectId) (m : Machine) : Option World := do
  let t ← place m.heap p.output (.object i)
  guard (resolve t (looked p i))
  let o ← t.node i
  guard (decide (o.prototype = some StringFlags.prototype))
  guard (resolve t (finalPath p))
  return t

def Checked (p : Program) (i : ObjectId) (m : Machine) (t : World) :=
  Placed m.heap p.output (.object i) t ∧ Resolved t (looked p i) ∧
    (∀ realm, Lineage.objectGet realm t (.object i) =
      some (.normal (.object StringFlags.prototype),t)) ∧ Resolved t (finalPath p)

theorem checked (ok : observe p i m = some t) : Checked p i m t := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨o,e,f⟩ := Assign.bind_some_iff.mp d
  obtain ⟨_,g,k⟩ := Assign.bind_some_iff.mp f
  obtain ⟨_,l,last⟩ := Assign.bind_some_iff.mp k
  cases last
  refine ⟨placed a,resolved (GeneratorMeta.guarded c),fun _ => ?_,
    resolved (GeneratorMeta.guarded l)⟩
  rw [Lineage.object_agrees]
  refine Lineage.direct_iff.mpr ⟨o,e,?_⟩
  rw [of_decide_eq_true (GeneratorMeta.guarded g)]
  rfl

def run (p : Program) : Option World := do
  let (x,h) ← setup p
  let (i,m) ← invoke p x h
  observe p i m

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ x h i m t, Ready p x h ∧ Invoked p x h i m ∧ Stored p x i m ∧ Checked p i m t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some t =>
    obtain ⟨⟨x,h⟩,a,b⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨i,m⟩,c,d⟩ := Assign.bind_some_iff.mp b
    exact ⟨x,h,i,m,t,ready a,invoked c,stored (invoked c),checked d⟩

end JsProof.Test262.RegExpNewTarget
