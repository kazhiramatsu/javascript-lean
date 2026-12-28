import Test262ChainReceiverTarget

/-!
Reflect.construct(Foo, [], Base). Actual function slots, distinct constructor identities, a real array length read and the selected newTarget are checked before evaluating Foo.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainReceiver
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ObjectBox (World State Brand put)
open ChainFlow (Ops run Runs run_iff data call_receiver)
open AssignmentProperty (Layout)

namespace Target
open FunctionNew (ordinary)
open Objects.ClassDefinition (Callable Constructible constructor_iff)

def setup (strict init : Bool) : Option (Frame × World) := do
  let (global,h) := (FunctionNew.base ({} : State)).allocate {prototype := some 0}
  let (ap,h) := h.allocate (Objects.Arrays.build (some 0) 0 [])
  let (base,h) := ordinary h "Base" 0
  let (foo,h) := ordinary h "Foo" 1
  let h := put (put h "Base" (.object base)) "Foo" (.object foo)
  let (fn,h) := ordinary h "" 0
  let (.normal v,t) ← ordinaryCall global fn strict h | none
  let t := put t "newTargetContext" v
  let t := save t init (.primitive .null)
  let (arr,u) := t.allocate (Objects.Arrays.build (some ap) 0 [])
  pure (⟨global,base,foo,fn,arr⟩,u)

/-- Only two identities have constructor roles at this call site.
The empty Array literal supplies no arguments through CreateListFromArrayLike. -/
def role (r : Frame) (id : ObjectId) : Option Callable :=
  if id = r.foo ∨ id = r.base then some .ordinary else none

def gate (r : Frame) (h : World) : Option Unit := do
  guard (ObjectBox.lookup h "Foo" = some (.object r.foo))
  let target ← role r r.foo
  guard (target.constructor = true)
  guard (ObjectBox.lookup h "Base" = some (.object r.base))
  let newTarget ← role r r.base
  guard (newTarget.constructor = true)
  guard (r.foo ≠ r.base)
  let (.normal v,_) ← data h (.object r.list) (str "length") (.object r.list) | none
  guard (v = num 0)

def Ready (r : Frame) (h : World) :=
  ∃ target newTarget,
    ObjectBox.lookup h "Foo" = some (.object r.foo) ∧ role r r.foo = some target ∧
    Constructible target ∧ ObjectBox.lookup h "Base" = some (.object r.base) ∧
    role r r.base = some newTarget ∧ Constructible newTarget ∧ r.foo ≠ r.base ∧
    data h (.object r.list) (str "length") (.object r.list) = some (.normal (num 0),h)

theorem gate_iff {r h} : gate r h = some () ↔ Ready r h := by
  constructor
  · intro ok
    obtain ⟨_,f,ok⟩ := unpack ok
    obtain ⟨x,roleX,ok⟩ := unpack ok
    obtain ⟨_,fx,ok⟩ := unpack ok
    obtain ⟨_,b,ok⟩ := unpack ok
    obtain ⟨y,roleY,ok⟩ := unpack ok
    obtain ⟨_,fy,ok⟩ := unpack ok
    obtain ⟨_,ne,ok⟩ := unpack ok
    obtain ⟨⟨c,t⟩,size,ok⟩ := unpack ok
    obtain ⟨_,_,_,eq,_⟩ := ChainFlow.data_get size
    cases eq
    have eq := allowed ok
    cases eq
    exact ⟨x,y,allowed f,roleX,constructor_iff.mp (allowed fx),allowed b,roleY,
      constructor_iff.mp (allowed fy),allowed ne,size⟩
  · rintro ⟨_,_,f,x,fx,b,y,by',ne,size⟩
    exact repack (permit f) (repack x (repack (permit (constructor_iff.mpr fx))
      (repack (permit b) (repack y (repack (permit (constructor_iff.mpr by'))
        (repack (permit ne) (repack size (permit rfl))))))))

theorem Ready.empty {r h} (ok : Ready r h) :
    ∀ call, Objects.Get call h r.list (key "length") (.object r.list)
      h.nodes.length (.normal (num 0),h) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,size⟩ := ok
  obtain ⟨_,_,key,eq,get⟩ := ChainFlow.data_get size
  cases eq; cases key
  exact get

def client (strict init written : Bool) : Option World := do
  let (r,h) ← setup strict init
  gate r h
  let (.normal (.object fresh),u) ← build r strict written h | none
  guard (fresh = h.nodes.length)
  pure u

def Executed (strict init written : Bool) (t : World) : Prop :=
  ∃ r h, setup strict init = some (r,h) ∧ Ready r h ∧
    FunctionNew.Base.Constructed calls (body r strict written) 0 r.base h.nodes.length h
      (.normal (.object h.nodes.length),t)

theorem client_iff {strict init written t} :
    client strict init written = some t ↔ Executed strict init written t := by
  constructor
  · intro ok
    obtain ⟨⟨r,h⟩,declared,ok⟩ := unpack ok
    obtain ⟨⟨⟩,g,ok⟩ := unpack ok
    obtain ⟨⟨c,u⟩,got,ok⟩ := unpack ok
    cases c with
    | typeError | throwValue => cases ok
    | normal v =>
      cases v with
      | object i =>
        obtain ⟨_,result,eq⟩ := unpack ok
        cases eq
        have same : i = h.nodes.length := allowed result
        rw [same] at got
        exact ⟨r,h,declared,gate_iff.mp g,FunctionNew.Base.construct_iff.mp got⟩
      | _ => cases ok
  · rintro ⟨_,_,declared,g,built⟩
    exact repack declared (repack (gate_iff.mpr g)
      (repack (FunctionNew.Base.construct_iff.mpr built) (repack (permit rfl) rfl)))

end Target

end JsProof.Test262.ChainReceiver
