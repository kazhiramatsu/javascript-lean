import Test262PrototypeGlobalsValues

/-! Abstract calls select by intrinsic identity. The getter-free argument
language still evaluates the base and each argument before the check for
a callable target. This fragment permits only data descriptors. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeGlobals
open Objects
open DescriptorScripts (V)
open Values (Text)

abbrev Answer := Outcome State V

def isMethod (base : ObjectId) (field : String) (fn : ObjectId) :=
  decide (read initial base (key field) = some (.object fn))

def inherited (h : World) (base value : ObjectId) : Option Answer := do
  let (.normal v,t) ← Lineage.isPrototypeOf realm h (.object base) (.object value) | none
  return (.normal (boolean v),t)

def ordinaryCall (h : World) (ref : Reference) (args : List V) : Option Answer := do
  let .object fn := ref.2 | return (.typeError,h)
  if !(callable fn) then return (.typeError,h)
  if fn == parent then return (.normal .undef,h)
  let some self := ref.1 | none
  if isMethod root "toString" fn then
    Tagging.run tags h (.object self)
  else if isMethod parent "call" fn && isMethod root "toString" self then
    let [.object i] := args | none
    Tagging.run tags h (.object i)
  else if isMethod root "hasOwnProperty" fn then
    let [.primitive (.text k)] := args | none
    guard (allowed h k)
    let o ← h.node self
    return (.normal (boolean (o.own (.string k)).isSome),h)
  else if isMethod root "isPrototypeOf" fn then
    let [.object i] := args | none
    inherited h self i
  else none

theorem accepts_arguments (h : World) (receiver : Option ObjectId) (args : List V) :
    ordinaryCall h (receiver,.object parent) args = some (.normal .undef,h) := rfl

theorem not_callable (h : World) (receiver : Option ObjectId) (args : List V) :
    ordinaryCall h (receiver,.object root) args = some (.typeError,h) := rfl

def apply (h : World) (p : Path) (args : List Atom) : Option Answer := do
  let ref ← resolve h p
  let vs ← args.mapM (atom h)
  ordinaryCall h ref vs

theorem applied_iff {h : World} {p : Path} {args : List Atom} {out : Answer} :
    apply h p args = some out ↔
      ∃ base vs, resolve h p = some base ∧ args.mapM (atom h) = some vs ∧
        ordinaryCall h base vs = some out := by
  constructor
  · intro ok
    obtain ⟨base,got,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨vs,built,run⟩ := Assign.bind_some_iff.mp more
    exact ⟨base,vs,got,built,run⟩
  · rintro ⟨base,vs,got,built,run⟩
    exact Assign.bind_some_iff.mpr ⟨base,got,Assign.bind_some_iff.mpr ⟨vs,built,run⟩⟩

def snapshot (h : World) (i : ObjectId) (k : Text) : Option Answer := do
  guard (allowed h k)
  let o ← h.node i
  match o.own (.string k) with
  | none => return (.normal .undef,h)
  | some d =>
    let .data .. := d | none
    let (j,t) := h.allocate (DescriptorScripts.attributes d)
    return (.normal (.object j),t)

inductive Expression where
  | atom (e : Atom)
  | typeOf (e : Atom)
  | call (p : Path) (args : List Atom)
  | member (p : Path) (k : Text)
  | snapshot (p : Path) (k : Text)
  | extensible (p : Path)
  | prevent (p : Path)
  deriving Repr, Lean.ToExpr

def eval (h : World) : Expression → Option Answer
  | .atom e => do return (.normal (← atom h e),h)
  | .typeOf e => do return (.normal (typeOf (← atom h e)),h)
  | .call p args => apply h p args
  | .member p k => do
    let i ← objectAt h p
    guard (allowed h k)
    let found ← Objects.search h i (.string k) h.nodes.length
    return (.normal (boolean found.isSome),h)
  | .snapshot p k => do snapshot h (← objectAt h p) k
  | .extensible p => do
    let i ← objectAt h p
    let (.normal b,t) ← Integrity.ordinary.extensible h i | none
    return (.normal (boolean b),t)
  | .prevent p => do
    let i ← objectAt h p
    let (.normal true,t) ← Integrity.ordinary.prevent h i | none
    return (.normal (.object i),t)

theorem extensible_root :
    eval initial (.extensible ⟨"Object",["prototype"]⟩) =
      some (.normal (boolean true),initial) := rfl

theorem locked_root :
    let p : Path := ⟨"Object",["prototype"]⟩
    ∃ h, eval initial (.prevent p) = some (.normal (.object root),h) ∧
      eval h (.extensible p) = some (.normal (boolean false),h) :=
  ⟨_,rfl,rfl⟩

end JsProof.Test262.PrototypeGlobals
