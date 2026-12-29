import Test262ErrorRenderRealm
import Test262ErrorFamilyRealm

/-!
ECMA-262 (2025) §§7.1.1, 7.1.17, 20.5.1.1 and 20.5.6.1.1. Define the hidden data property only after successful coercion. A failed conversion retains its heap and cannot start InstallErrorCause. Both orderings of the two shadowing properties force the same ordinary lookup order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorAbrupt
open JsProof.Values JsProof.Objects
open Objects.ErrorText (nameKey messageKey defaultName)
open Objects.Conversion (toStringKey valueOfKey)
open GlobalVisibility (ascii varKey)
open ErrorRender (ops text)
open ErrorFamily (Family)

abbrev V := Objects.Value
abbrev Store := Heap Unit

def initMessage (ops : Strings.Ops S) (h : Heap S) (i : ObjectId) (v : V) :
    Option (Outcome S Unit) := do
  if v = .undef then return (.normal (),h)
  let result ← Strings.toText ops h v
  result.bind fun s t => do
    let o ← t.node i
    guard o.extensible
    guard (o.own messageKey).isNone
    return (.normal (),t.setNode i (o.put messageKey (.data (text s) true false true)))

theorem absent (ops : Strings.Ops S) (h : Heap S) (i : ObjectId) :
    initMessage ops h i .undef = some (.normal (),h) := rfl

theorem rejected {ops : Strings.Ops S} {h t : Heap S} (v : V) (i : ObjectId)
    (given : v ≠ .undef) (bad : Strings.toText ops h v = some (.typeError,t)) :
    initMessage ops h i v = some (.typeError,t) := by
  rw [initMessage,ite_eq_right given,bad]
  rfl

theorem before_cause {ops : Strings.Ops S} {h t : Heap S} (v : V) (i : ObjectId)
    (given : v ≠ .undef) (bad : Strings.toText ops h v = some (.throwValue e,t))
    (cause : Heap S → Option (Outcome S Unit)) :
    (initMessage ops h i v).bind (fun r => r.bind fun _ u => cause u) =
      some (.throwValue e,t) := by
  rw [initMessage,ite_eq_right given,bad]
  rfl

theorem installed {ops : Strings.Ops S} {h t : Heap S} {i : ObjectId}
    {o : Object} (given : v ≠ Objects.Value.undef)
    (value : Strings.toText ops h v = some (.normal s,t))
    (fresh : t.node i = some o) (ext : o.extensible = true) (clear : o.own messageKey = none) :
    ∃ u made, initMessage ops h i v = some (.normal (),u) ∧ u.node i = some made ∧
      made.own messageKey = some (.data (text s) true false true) ∧
      (∀ key, key ≠ messageKey → made.own key = o.own key) ∧
      ∀ j, j ≠ i → u.node j = t.node j := by
  let result := o.put messageKey (.data (text s) true false true)
  refine ⟨_,result,?_,Heap.node_setNode fresh result,Object.own_put _ _ _,
    fun _ ne => Object.own_put_other _ ne _,fun _ ne => Heap.node_setNode_other _ ne _⟩
  rw [initMessage,ite_eq_right given,value]
  dsimp only [Option.bind_eq_bind,Option.bind,Outcome.bind]
  rw [fresh]
  dsimp only [Option.bind]
  rw [ext,clear]
  rfl

def blocked (reverse : Bool) : Object :=
  let a := (toStringKey,Descriptor.data .undef true true true)
  let b := (valueOfKey,Descriptor.data .undef true true true)
  { prototype := some 0,properties := if reverse then [b,a] else [a,b] }

def rejectedText (call : Calls S) (h : Heap S) (v : V) :=
  Strings.Coerced (ops call) h v .string (ops call).codec.asText (.typeError,h)

theorem symbol_rejected (call : Calls S) (h : Heap S) (sym : SymbolId) :
    rejectedText call h (.symbol sym) :=
  .value (x:=.symbol sym) rfl rfl

theorem missing_both {h : Heap S} (call : Calls S) (i : ObjectId) (reverse : Bool)
    (size : 2 ≤ h.nodes.length) (root : h.node 0 = some {})
    (own : h.node i = some (blocked reverse)) :
    rejectedText call h (.object i) := by
  have ex : Get call h i (.symbol 1) (.object i) 2 (.normal .undef,h) :=
    ⟨none,.parent own (by cases reverse <;> rfl) rfl (.missing root rfl rfl),.absent⟩
  have ts : Get call h i toStringKey (.object i) 2 (.normal .undef,h) :=
    ⟨some ⟨i,.data .undef true true true⟩,.own own (by cases reverse <;> rfl),.data⟩
  have vo : Get call h i valueOfKey (.object i) 2 (.normal .undef,h) :=
    ⟨some ⟨i,.data .undef true true true⟩,.own own (by cases reverse <;> rfl),.data⟩
  refine .typeError (Conversion.Exotic.FromObject.fallback (method:=.undef)
    (get_iff.mp (ex.mono size)) rfl ?_)
  exact .fallback (second:=(.normal none,h))
    (.skipped (v:=.undef) (get_iff.mp (ts.mono size)) rfl)
    (.skipped (v:=.undef) (get_iff.mp (vo.mono size)) rfl)

end JsProof.Test262.ErrorAbrupt
