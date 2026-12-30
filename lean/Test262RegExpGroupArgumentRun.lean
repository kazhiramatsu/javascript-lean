import Test262RegExpGroupArgumentInvoke

/-! The expected value is only available through its own global
binding. It does not influence the matcher or the replacement function. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpGroupArgument
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpSymbolCall (binding)
open RegExpTemplate (text Frame library)
open RegExpCursorStore (declare declared)
open RegExpSubstitution (budget)
open RegExpReplace (parameters argument functional Material unboxed)

def initial : World :=
  let h := RegExpTemplate.initial
  let g := ((h.node globalId).getD {}).put (key "undefined") (.data .undef false false false)
  h.setNode globalId g

def pre (p : Program) : List Lookup :=
  match p.want with
  | none => [binding "undefined" .undef]
  | some _ => []

def post (p : Program) : List Lookup :=
  [binding p.expected (argument p.want),binding p.actual (argument p.want)]

def run (p : Program) : Option World := do
  let v ← declare initial [p.expected,p.actual]
  guard (resolve v (pre p))
  let h ← place v p.expected (argument p.want)
  let (_,t) ← invoke p h
  guard (resolve t (post p))
  return t

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ v h result t,
    (∀ strict, RegExpCursorStore.Declared strict initial [p.expected,p.actual] v) ∧
    Resolved v (pre p) ∧ Placed v p.expected (argument p.want) h ∧
    Invoked p h result t ∧ Resolved t (post p)

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some out =>
    obtain ⟨v,a,b⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨_,c,b⟩ := Assign.bind_some_iff.mp b
    obtain ⟨h,d,b⟩ := Assign.bind_some_iff.mp b
    obtain ⟨⟨result,t⟩,e,b⟩ := Assign.bind_some_iff.mp b
    obtain ⟨_,f,_⟩ := Assign.bind_some_iff.mp b
    exact ⟨v,h,result,t,declared a,resolved (GeneratorMeta.guarded c),placed d,invoked e,
      resolved (GeneratorMeta.guarded f)⟩

end JsProof.Test262.RegExpGroupArgument
