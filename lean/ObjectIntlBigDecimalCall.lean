import ObjectIntlBigDecimal
import ObjectIntlFormatInvoke

/-!
The intrinsic method sees the original primitive, even though GetV
has allocated a temporary wrapper. A new formatter is created before
option processing, without reading any globally replaceable binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.BigDecimal
open Values (Text)
open Locales (text)
open Format (key prototype)
open Digits.Access (Walk)

def state (p : Plan) : Bound.State :=
  ⟨[{},{},prototype 8,Format.holder,{},{},p.bag,{},{prototype:=some 4},
     {prototype:=some 4}],{}⟩

def arg (l : Site) (p : Plan) : List Value :=
  [text l.tag,if p = .standard then .undef else .object 6]

def readAt (p : Plan) (h : Bound.State) := if p = .standard then h.nodes.length else 6
def ready (p : Plan) (h : Bound.State) :=
  if p = .standard then (h.allocate {}).2 else h

def boxed (p : Plan) := ((state p).allocate {prototype:=some 2}).2
def fresh (p : Plan) := (Bound.create .number 3 (boxed p)).2

def invoke (l : Site) (p : Plan) : Invocation.Operations Bound.Data where
  realm := ⟨0,fun v => (Format.unpack v).map Format.Input.proto,fun s _ _ => s⟩
  get h i k v := Objects.get (fun _ _ _ t => (.typeError,t)) h i k v 2
  callable _ j := decide (j = 8)
  call h j self args := do
    let .primitive (.big z) := self | none
    guard (j = 8 ∧ args = arg l p)
    let created := (Bound.create .number 3 h).2
    let output ← render l.data p z
    return (.normal (text output),ready p created)

theorem options (p : Plan) (call : Calls Bound.Data) :
    Walk call (ready p (fresh p)) (readAt p (fresh p)) p.bag (Options.names .number) := by
  unfold ready readAt Plan.bag
  by_cases omitted : p = .standard
  · rw [ite_eq_left omitted,ite_eq_left omitted,ite_eq_left omitted]
    exact Format.empty call (Heap.node_allocate _ _) _
  · rw [ite_eq_right omitted,ite_eq_right omitted,ite_eq_right omitted]
    have hit : (fresh p).node 6 = some p.bag := rfl
    rw [Plan.bag,ite_eq_right omitted] at hit
    exact Digits.Access.walk call rfl hit (Digits.Access.plain _) _

structure Called (l : Site) (p : Plan) (z : Int) (u : Text) : Prop where
  direct : Format.Input.branded (.big z)
  freshSlot : (fresh p).extra.instances (boxed p).nodes.length = some ⟨.number,none⟩
  selected : Language.Necessary l.tag ∧ Canonical.normalized l.tag = l.tag
  walk : ∀ call, Walk call (ready p (fresh p)) (readAt p (fresh p)) p.bag (Options.names .number)
  result : Invocation.Invoked (invoke l p) (state p) (.primitive (.big z)) key (arg l p)
    (.normal (text u),ready p (fresh p))
  exactResult : Formatted l.data p z u
  stable : ∀ d : Data, d.group = l.data.group → d.point = l.data.point →
    (p.percent = true → d.percentGap = l.data.percentGap) → Formatted d p z u

theorem called {l : Site} {p : Plan} {z : Int} {u : Text}
    (ok : render l.data p z = some u) : Called l p z u := by
  refine ⟨Format.Input.checked _,(Bound.created .number 3 (boxed p)).2.2,
    ⟨(locale l).1,(locale l).2.1⟩,options p,?_,formatted ok,fun _ => dataChange ok⟩
  refine Invocation.Invoked.method (t:=boxed p) (fn:=.object 8)
    (.property (t:=boxed p) (i:=(state p).nodes.length) rfl ?_) (.called rfl ?_)
  · exact Objects.get_iff.mp ⟨some ⟨2,.data (.object 8) true false true⟩,
      .parent (o:={prototype:=some 2}) (Heap.node_allocate (state p) _) rfl rfl
        (.own (n:=0) (o:=prototype 8) rfl (Object.own_put _ _ _)),.data⟩
  · dsimp only [invoke]
    rw [guard,ite_eq_left (And.intro rfl rfl),ok];rfl

end JsProof.Objects.Intl.BigDecimal
