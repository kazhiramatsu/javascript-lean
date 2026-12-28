import Test262RegExpMatchGate
import Test262RegExpModifierCreate

/-! Assign the well-known symbol property or the ordinary constructor
property before invoking RegExp. Resolve each reference before evaluating
the right-hand side. Fresh arrays and Symbols use the shared Script heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMark
open Objects
open StringScripts (World getter matchKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpMatchReject (put written)
open RegExpModifier (ctorName)
open SpeciesConstructor (ctorKey)
open StringMatchIterator (ctor)

inductive RHS where
  | primitive (v : Values.Datum)
  | array | symbol | intrinsic
  deriving Repr, Lean.ToExpr

def symbol : Lookup :=
  ⟨RegExpIterator.globalId,PrimitiveHome.key "Symbol",.object RegExpIterator.symbolId⟩

def evaluate (h : World) : RHS → Option (Objects.Value × World)
  | .primitive d => some (.primitive d,h)
  | .array => StringScripts.simple (.array none) h
  | .intrinsic => if ctorName.check h then some (.object ctor,h) else none
  | .symbol => if symbol.check h then StringScripts.atom (.symbol none) h else none

inductive Evaluated (h : World) : RHS → Objects.Value → World → Prop where
  | primitive : Evaluated h (.primitive d) (.primitive d) h
  | array : Arrays.literal (some 1) [] = some o →
      h.allocate o = (j,t) → h.node j = none →
      Evaluated h .array (.object j) {t with extra.arrays := (j,none) :: t.extra.arrays}
  | intrinsic : ctorName.Read h → Evaluated h .intrinsic (.object ctor) h
  | symbol : symbol.Read h → (∀ w : Symbols.Constant, w.id ≠ j) →
      j = Symbols.firstFree + h.extra.issued →
      Evaluated h .symbol (.symbol j) {h with extra.issued := h.extra.issued+1}

theorem evaluated (ok : evaluate h e = some (v,t)) : Evaluated h e v t := by
  cases e with
  | primitive => cases ok;exact .primitive
  | array =>
    cases ok
    exact .array (o := Arrays.build (some 1) 0 []) rfl rfl (h.allocate_fresh (Arrays.build (some 1) 0 []))
  | intrinsic =>
    rw [evaluate] at ok
    split at ok
    next good => cases ok;exact .intrinsic (Lookup.read good)
    next => cases ok
  | symbol =>
    rw [evaluate] at ok
    split at ok
    next good =>
      cases ok
      exact .symbol (Lookup.read good)
        (fun w => Symbols.fresh_distinct w _ (Nat.le_add_right Symbols.firstFree _)) rfl
    next => cases ok

inductive Target where
  | marker | constructor
  deriving Repr, Lean.ToExpr, DecidableEq

def Target.key : Target → Key
  | .marker => matchKey
  | .constructor => ctorKey

def Target.path : Target → List Lookup
  | .marker => RegExpMatch.symbol "match" Symbols.Constant.matching.id
  | .constructor => []

structure Edit where
  target : Target
  value : RHS
  deriving Repr, Lean.ToExpr

def assign (i : ObjectId) (h : World) (e : Edit) : Option World := do
  if resolve h e.target.path then
    let (v,t) ← evaluate h e.value
    put t i e.target.key v
  else none

def Assigned (i : ObjectId) (h : World) (e : Edit) (u : World) :=
  Resolved h e.target.path ∧ ∃ v t, Evaluated h e.value v t ∧
    Objects.Set getter t i e.target.key v (.object i) 3 (.normal true,u)

theorem assigned (ok : assign i h e = some u) : Assigned i h e u := by
  unfold assign at ok
  split at ok
  next path =>
    obtain ⟨⟨v,t⟩,rhs,done⟩ := Assign.bind_some_iff.mp ok
    exact ⟨resolved path,v,t,evaluated rhs,written done⟩
  next => cases ok

end JsProof.Test262.RegExpMark
