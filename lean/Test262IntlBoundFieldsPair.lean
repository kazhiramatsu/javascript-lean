import ObjectIntlBoundFieldsPair
import Test262IntlBoundFieldsRead

/-!
Evaluate the actual Script var bindings and the inherited accessor on
two successive service instances. Each access uses the original receiver.
A separate all-heaps theorem explains why cache identities differ.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlBoundFields
open Values Objects


open Intl.Bound (State Service Data create remember getter)
open IntlBound (global holder calls)
open GeneratorMeta (key str)

def slot (o : Object) (k : String) (v : Objects.Value) := o.put (key k) (TopLevel.varProperty v)
def first (s : Service) := slot global (receiver s) .undef
def second (s : Service) := slot (first s) s.key .undef
def third (s : Service) := slot (second s) (other s) .undef
def one (s : Service) := (IntlBound.initial s).setNode 2 (first s)
def two (s : Service) := (one s).setNode 2 (second s)
def three (s : Service) := (two s).setNode 2 (third s)

def a (s : Service) := (create s 5 (three s)).2
def g1 (s : Service) := slot (third s) (receiver s) (.object 7)
def p (s : Service) := (a s).setNode 2 (g1 s)
def b (s : Service) := (remember s 1 7 (p s)).2
def g2 (s : Service) := slot (g1 s) s.key (.object 8)
def q (s : Service) := (b s).setNode 2 (g2 s)
def c (s : Service) := (create s 5 (q s)).2
def g3 (s : Service) := slot (g2 s) (other s) (.object 9)
def r (s : Service) := (c s).setNode 2 (g3 s)
def d (s : Service) := (remember s 1 9 (r s)).2

def Ready (s : Service) (h : State) :=
  IntrinsicOwn.Reads h 2 (key "Intl") (.object 3) ∧
  IntrinsicOwn.Reads h 3 (key s.name) (.object 4) ∧
  IntrinsicOwn.Reads h 4 (key "prototype") (.object 5)

theorem paths (s : Service) (h : State) (o : Object) (node : h.node 2 = some o)
    (root : o.own (key "Intl") = some (.data (.object 3) true false true))
    (home : h.node 3 = some (IntlBound.intl s))
    (ctor : h.node 4 = some IntlBound.constructor) : Ready s h :=
  ⟨IntrinsicOwn.reads node root,IntrinsicOwn.reads home (Object.own_put ..),
    IntrinsicOwn.reads ctor (Object.own_put ..)⟩

structure Pair (s : Service) (strict : Bool) : Prop where
  available : GlobalVar.Introduced 2 strict (IntlBound.initial s) (key (receiver s)) (one s)
  localFn : GlobalVar.Introduced 2 strict (one s) (key s.key) (two s)
  next : GlobalVar.Introduced 2 strict (two s) (key (other s)) (three s)
  firstPath : Ready s (three s)
  receiver : create s 5 (three s) = (7,a s)
  init : ∀ call, GlobalVar.Placed 2 call strict (a s) (key (IntlBoundFields.receiver s)) (.object 7) (p s)
  fetch : IntlBound.Access s (p s) (b s)
  save : ∀ call, GlobalVar.Placed 2 call strict (b s) (key s.key) (.object 8) (q s)
  kind : IntrinsicType.typeOf (fun i => ((q s).extra.captures i).isSome) (.object 8) = str "function"
  left : IntrinsicOwn.Reads (q s) 2 (key (IntlBoundFields.receiver s)) (.object 7)
  again : IntlBound.Access s (q s) (q s)
  same : IntrinsicOwn.Reads (q s) 2 (key s.key) (.object 8)
  secondPath : Ready s (q s)
  receiver2 : create s 5 (q s) = (9,c s)
  save2 : ∀ call, GlobalVar.Placed 2 call strict (c s) (key (other s)) (.object 9) (r s)
  fetch2 : ∀ legacy fallback, Get (calls s legacy fallback) (r s) 9 (key s.key) (.object 9) 2
    (.normal (.object 10),d s)
  previous : IntrinsicOwn.Reads (d s) 2 (key s.key) (.object 8)
  distinct : (8 : ObjectId) ≠ 10 ∧
    (d s).extra.captures 8 = some (s,7) ∧ (d s).extra.captures 10 = some (s,9)
  independent : ∀ h proto fn, Intl.BoundFields.Pair s proto fn h

theorem paired (s : Service) (strict : Bool) : Pair s strict := by
  refine ⟨GlobalVar.introduced ?_ strict,GlobalVar.introduced ?_ strict,GlobalVar.introduced ?_ strict,
    paths s _ (third s) rfl ?_ rfl rfl,rfl,
    fun call => GlobalVar.placed call ?_ strict,
    IntlBound.access rfl rfl (Intl.Bound.first (s:=s) (h:=p s) (i:=7) rfl 1),
    fun call => GlobalVar.placed call ?_ strict,rfl,
    IntrinsicOwn.reads (o:=g2 s) (w:=true) (e:=true) (c:=false) rfl ?_,
    IntlBound.access rfl rfl (Intl.Bound.reused (s:=s) (h:=q s) (i:=7) (f:=8) rfl 1),
    IntrinsicOwn.reads (o:=g2 s) (w:=true) (e:=true) (c:=false) rfl ?_,
    paths s _ (g2 s) rfl ?_ rfl rfl,rfl,fun call => GlobalVar.placed call ?_ strict,?_,
    IntrinsicOwn.reads (o:=g3 s) (w:=true) (e:=true) (c:=false) rfl ?_,
    ⟨by decide,rfl,rfl⟩,fun h proto fn => Intl.BoundFields.independent s proto fn h⟩
  all_goals try (cases s <;> rfl)
  intro legacy fallback
  have run : getter s 1 legacy fallback (.object 9) (r s) = (.normal (.object 10),d s) :=
    Intl.Bound.first (h:=r s) (s:=s) (i:=9) rfl 1 legacy fallback
  refine ⟨_,Search.parent (o:={prototype:=some 5}) rfl rfl rfl
    (Search.own (o:=holder s) rfl (Object.own_put ..)),?_⟩
  rw [← run]
  exact Objects.Read.getter

end JsProof.Test262.IntlBoundFields
