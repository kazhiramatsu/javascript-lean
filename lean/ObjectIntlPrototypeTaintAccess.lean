import ObjectIntlPrototypeTaintInstall
import ObjectIntlEmptyOptionsFresh
import ObjectIntlIgnoredRealm

/-!
The projected prototype can contain inherited setter-only descriptors.
An ordinary property read then returns undefined. DefineOwnProperty
on the receiver still creates its own data slot without invoking any
setter. In contrast, Set on a bare receiver invokes the throwing hook.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PrototypeTaint
open Values (Text)
open Options (field ascii)
open Locales (text)
open Ignored (Store)

def empty : Object := {prototype:=some 0}
def setter : Object := {prototype:=some 0}
def realm (ks : List String) (o : Object) : Store :=
  ⟨{} :: o :: empty :: List.replicate (slots ks).length setter,()⟩
def world (ks : List String) (o : Object) := (realm ks o).setNode 0 (root ks)
def thrower : Calls Unit := fun _ _ _ h =>
  (.throwValue (.object h.nodes.length),(h.allocate {prototype:=some 2}).2)

def child (ks : List String) := world ks empty

theorem silence {h : Store} {o : Object} {k : Key}
    (shape : Shape o) (present : h.node 0 = some o) (v : Value) (call : Calls Unit) :
    Get call h 0 k v 1 (.normal .undef,h) := by
  cases prior : o.own k with
  | none => exact ⟨_,.missing present prior shape.parent,.absent⟩
  | some d =>
    obtain ⟨_,rfl⟩ := shape.only _ _ prior
    exact ⟨_,.own present prior,.missing⟩

theorem inheritedRead {h : Store} {o p : Object} {k : Key}
    (shape : Shape p) (present : h.node 0 = some p) (item : h.node 1 = some o)
    (rooted : o.prototype = some 0) (miss : o.own k = none) (call : Calls Unit) :
    Get call h 1 k (.object 1) 2 (.normal .undef,h) := by
  obtain ⟨d,path,result⟩ := silence (k:=k) shape present (.object 1) call
  exact ⟨d,.parent item miss rooted path,result⟩

theorem wouldThrow {ks : List String} {k : Key} (member : k ∈ slots ks) (v : Value) :
    set thrower (child ks) 1 k v (.object 1) 2 =
      some (.throwValue (.object (child ks).nodes.length),((child ks).allocate {prototype:=some 2}).2) := by
  obtain ⟨i,imp⟩ := (installed ks).inherited k member
  have path : Search (child ks) 1 k 2 (some ⟨0,trap i⟩) :=
    .parent (o:=empty) rfl rfl rfl (.own (o:=root ks) rfl imp)
  rw [set,search_iff.mp path]
  rfl

def written (k : Key) (v : Value) := empty.put k (.fresh v)

structure DefinedOwn (ks : List String) (k : Key) (v : Value) : Prop where
  created : Properties.Applied empty k (.full (.fresh v)) (written k v)
  own : (written k v).own k = some (.fresh v)
  sameParent : (world ks (written k v)).node 0 = some (root ks)
  read : ∀ call, Get call (world ks (written k v)) 1 k (.object 1) 2 (.normal v,world ks (written k v))
  contrast : k ∈ slots ks → set thrower (child ks) 1 k v (.object 1) 2 =
    some (.throwValue (.object (child ks).nodes.length),((child ks).allocate {prototype:=some 2}).2)

theorem definedOwn (ks k v) : DefinedOwn ks k v := by
  refine ⟨Properties.define_iff.mp ((Properties.create_iff rfl).mpr ⟨rfl,rfl,rfl⟩),
    Object.own_put ..,rfl,fun _ => ?_,fun hit => wouldThrow hit _⟩
  exact ⟨_,.own (o:=written k v) rfl (Object.own_put ..),.data⟩

def matcher := field "localeMatcher"
def lookup := text (ascii "lookup")
def bag := written matcher lookup
def value (k : Key) := if k = matcher then lookup else Value.undef

theorem observed (ks : List String) (k : Key) (call : Calls Unit) :
    Get call (world ks bag) 1 k (.object 1) 2 (.normal (value k),world ks bag) := by
  unfold value
  split
  next yes => subst k; exact (definedOwn ks matcher lookup).read call
  next no =>
    exact inheritedRead (o:=bag) (installed ks).output rfl rfl rfl
      (Object.own_put_other empty no (.fresh lookup)) call

inductive Read (ks : List String) (call : Calls Unit) : List Key → List Value → Prop where
  | done : Read ks call [] []
  | step : Get call (world ks bag) 1 k (.object 1) 2 (.normal v,world ks bag) →
    Read ks call keys values → Read ks call (k::keys) (v::values)

theorem readAll (ks : List String) (call : Calls Unit) (keys : List Key) :
    Read ks call keys (keys.map value) := by
  induction keys with
  | nil => exact .done
  | cons key _ ih => exact .step (observed ..) ih

end JsProof.Objects.Intl.PrototypeTaint
