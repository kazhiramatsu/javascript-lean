import Test262DateOrderRead
import ObjectIteratorAppend

/-!
Allocate each valueOf independently. Resolve each source reference
against its own binding, including repeated references. A successful
ToPrimitive runs through the lookup of @@toPrimitive and valueOf on
that object. The only callbacks use a counter or intrinsic push on a
fresh array whose prototype has no indexed setters.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateOrder
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open Values (Text)
open DateTable.Example (table world)
open DateBrand (closure argument)
open GeneratorMeta (unpack guarded)

def initial : World Nat := world 0
def date := initial.heap.nodes.length
def born := initial.push (DateRealm.plain table.realm) (some .invalid)
def logId := born.heap.nodes.length

def prepare : Claim → World Nat
  | .count _ => born
  | .items _ => born.push (Arrays.build (some table.realm.arrayProto) 0 []) none

structure Handle where
  source : Binding
  obj : ObjectId
  fn : ObjectId

abbrev Scope := List Handle

def install : List Binding → World Nat → Scope × World Nat
  | [],w => ([],w)
  | b::bs,w =>
    let f := w.heap.nodes.length
    let a := w.push (closure table.realm) none
    let i := a.heap.nodes.length
    let (xs,t) := install bs (a.push (argument table.realm f) none)
    (⟨b,i,f⟩::xs,t)

def Scope.args (env : Scope) (ids : List String) : Option (List V) :=
  ids.mapM fun x => do
    let b ← env.find? (·.source.name == x)
    return .object b.obj

def Scope.target (env : Scope) (v : V) : Option Handle := do
  let .object f := v | none
  env.find? (·.fn == f)

def effect (h : Heap Nat) : Option Text → Option (Heap Nat)
  | none => some (DateHook.increment h)
  | some x => Iteration.Append.push h logId [.primitive (.text x)]

def ops (env : Scope) : Conversion.Operations Nat where
  get h i k := get DateHook.inert h i k (.object i) 2
  callable _ v := (env.target v).isSome
  call h v self vs := do
    let b ← env.target v
    guard (decide (self = .object b.obj ∧ vs = []))
    return (.normal (Epoch.finite 0).value,← effect h b.source.message)

def coerce (env : Scope) (v : V) (w : World Nat) : Option (Objects.Completion Epoch × World Nat) := do
  let (.normal ans,h) ← Conversion.Exotic.run (ops env) 0 w.heap (some .number) v | none
  guard (decide (ans = (Epoch.finite 0).value))
  return (.normal (.finite 0),{w with heap := h})

theorem conversion {env v w n t} (ok : coerce env v w = some (.normal n,t)) :
    n = .finite 0 ∧ Conversion.Exotic.Converts (ops env) 0 w.heap (some .number) v
      (.normal (Epoch.finite 0).value,t.heap) ∧ t.internal = w.internal := by
  obtain ⟨⟨c,h⟩,hit,post⟩ := unpack ok
  cases c with
  | normal ans =>
    obtain ⟨_,test,result⟩ := unpack post
    have eq : ans = (Epoch.finite 0).value := of_decide_eq_true (guarded test)
    subst ans
    cases result
    exact ⟨rfl,Conversion.Exotic.run_iff.mp hit,rfl⟩
  | _ => cases post

theorem invoked {env h v self vs c t} (ok : (ops env).call h v self vs = some (c,t)) :
    ∃ b, env.target v = some b ∧ self = .object b.obj ∧ vs = [] ∧
      c = .normal (Epoch.finite 0).value ∧ effect h b.source.message = some t := by
  obtain ⟨b,hit,post⟩ := unpack ok
  obtain ⟨_,test,post⟩ := unpack post
  obtain ⟨u,changed,last⟩ := unpack post
  have ⟨receiver,empty⟩ : self = .object b.obj ∧ vs = [] := of_decide_eq_true (guarded test)
  cases last
  exact ⟨b,hit,receiver,empty,rfl,changed⟩

end JsProof.Test262.DateOrder
