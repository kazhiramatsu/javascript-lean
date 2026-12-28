import Test262ResourceInspect
import Test262SymbolPool

/-! ECMA-262 draft §§6.1.5.1 and 20.4.2.8. The two disposal symbols extend the 2025 symbol table, leaving its scripts and registry proofs reusable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceSymbols
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

/-- The first two slots in a resource realm are reserved for this
edition. Shift the 2025 identities and the entire symbol registry together. -/
def liftId (i : SymbolId) : SymbolId := i + 2

def registryKey (pool : Symbols.Pool) : SymbolId → Option Values.Text
  | 0 | 1 => none
  | n+2 => Symbols.keyFor pool n

theorem distinct (k j : Family) : marker k = marker j ↔ k = j := by
  cases k <;> cases j <;> decide

theorem disjoint (k : Family) (i : SymbolId) : marker k ≠ liftId i := by
  cases k <;> intro bad <;> cases bad

theorem registry_miss (k : Family) (p : Symbols.Pool) :
    registryKey p (marker k) = none := by cases k <;> rfl

theorem earlier (c : Symbols.Constant) (p : Symbols.Pool) :
    registryKey p (liftId c.id) = none := Symbols.well_known_miss p c

theorem interned (name : Values.Text) (p : Symbols.Pool) :
    let (i,t) := Symbols.intern name p
    registryKey t (liftId i) = some name := Symbols.key_recovers name p

def realm : World :=
  let h := ResourceStack.initial .sync
  let o := (ResourceStack.symbols.put (key "toStringTag")
    (fixed (.symbol (liftId Symbols.Constant.toStringTag.id)))).put (key "keyFor") (native 23)
  let t := h.setNode 19 o
  {t with
    nodes := t.nodes ++ [ResourceStack.fn]
    extra := {t.extra with store := {t.extra.store with functions := 23 :: t.extra.store.functions}}}

/-- The host returns a record with a second global and a separate
Function.prototype. Its Symbol constructor is fresh, but the two
well-known values are shared by the agent. -/
def createRealm (h : World) : World :=
  let foreign := {ResourceStack.symbols with prototype := some 25}
  let global : Object := {prototype := some 24}
  let record : Object := {}
  {h with nodes := h.nodes ++ [{},{prototype := some 24},foreign,
    global.put (key "Symbol") (native 26),record.put (key "global") (native 27)]}

def bound : Option World := do
  let h ← GlobalVar.introduce 2 realm (key "OSymbol")
  guard (h.nodes.length = 24)
  let t := createRealm h
  let .object g ← load .sync t 28 "global" | none
  let v ← load .sync t g "Symbol"
  GlobalVar.place 2 t (key "OSymbol") v

theorem imported {u} (ok : bound = some u) :
    ∃ h, GlobalVar.introduce 2 realm (key "OSymbol") = some h ∧
      Reads .sync (createRealm h) 28 "global" (.object 27) ∧
      Reads .sync (createRealm h) 27 "Symbol" (.object 26) ∧
      GlobalVar.place 2 (createRealm h) (key "OSymbol") (.object 26) = some u := by
  let h := (GlobalVar.introduce 2 realm (key "OSymbol")).getD realm
  have setup : GlobalVar.introduce 2 realm (key "OSymbol") = some h := by rfl
  refine ⟨h,setup,load_iff.mp ?_,load_iff.mp ?_,?_⟩
  · rfl
  · rfl
  · exact ok

theorem local_member (k : Family) :
    Reads .sync realm 19 (ResourceStack.disposeSymbol k) (.symbol (marker k)) := by
  apply load_iff.mp
  cases k <;> rfl

end JsProof.Test262.ResourceSymbols
