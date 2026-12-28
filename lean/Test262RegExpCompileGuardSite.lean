import Test262RegExpCompileAlias
import Test262SymbolRegistryCall
import Test262ArgumentsState

/-! Resolve an extracted Annex B method or a fresh branded receiver.
The description of one optional anonymous Symbol is the empty String.
Its identity is disjoint from all well-known symbols. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileGuard
open Objects
open RegExpRecompile (Machine initial method methodId)
open RegExpIterator (globalId callId symbolId)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpSetSite (Literal)
open StringScripts (getter)
open PrimitiveHome (key)

inductive Site where
  | borrowed (name : String) (symbol : Option String)
  | bound (name : String) (literal : Literal)
  deriving Lean.ToExpr

def Site.name : Site → String
  | .borrowed k _ | .bound k _ => k

def intrinsic : List Lookup :=
  [RegExpModifier.ctorName,RegExpModifier.proto,method StringFlags.prototype]

def symbolLookup : Lookup := ⟨globalId,key "Symbol",.object symbolId⟩
def localId := (Symbols.reserve (.localId 0 (some [])) []).1

theorem fresh_symbol :
    SymbolRegistryScript.invoke {} .current none (.primitive (.text [])) =
      some (SymbolRegistryScript.allocate {} (.create (some []))) ∧
    ∀ c : Symbols.Constant, c.id ≠ localId :=
  ⟨rfl,fun c => Symbols.fresh_distinct c _ (Nat.le_refl _)⟩

def names (name : String) : Option String → List String
  | none => [name]
  | some x => [name,x]

def symbol (m : Machine) : Option String → Option Machine
  | none => some m
  | some x => do
    if symbolLookup.check m.heap then
      let h ← GlobalVar.place globalId m.heap (key x) (.symbol localId)
      return {m with heap := h}
    else none

inductive Symbolic (m : Machine) : Option String → Machine → Prop where
  | none : Symbolic m none m
  | declared : symbolLookup.Read m.heap →
      (∀ strict, GlobalVar.Placed globalId getter strict m.heap (key x) (.symbol localId) h) →
      Symbolic m (some x) {m with heap := h}

theorem symbolic (ok : symbol m x = some t) : Symbolic m x t := by
  cases x with
  | none => cases ok;exact .none
  | some x =>
    rw [symbol] at ok
    split at ok
    next path =>
      obtain ⟨_,made,done⟩ := Assign.bind_some_iff.mp ok
      cases done
      exact .declared (Lookup.read path) (GlobalVar.placed getter made)
    next => cases ok

def prepare : Site → Option (ObjectId × Machine)
  | .bound k x => RegExpRecompile.start k x
  | .borrowed k opt => do
    let m ← RegExpCompileAlias.declare initial (names k opt)
    if resolve m.heap intrinsic then
      let t ← RegExpCompileAlias.put m k .undef methodId
      return (methodId,← symbol t opt)
    else none

inductive Prepared : Site → ObjectId → Machine → Prop where
  | bound : RegExpRecompile.Started k x i m → Prepared (.bound k x) i m
  | borrowed : RegExpCompileAlias.Declared initial (names k opt) m →
      Resolved m.heap intrinsic → RegExpCompileAlias.Put m k .undef methodId t →
      Symbolic t opt u → Prepared (.borrowed k opt) methodId u

theorem prepared (ok : prepare site = some (i,m)) : Prepared site i m := by
  cases site with
  | bound => exact .bound (RegExpRecompile.started ok)
  | borrowed =>
    obtain ⟨a,decl,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next path =>
      obtain ⟨t,set,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨u,make,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact .borrowed (RegExpCompileAlias.declared decl) (resolved path)
        (RegExpCompileAlias.put_ok set) (symbolic make)
    next => cases rest

def access (i : ObjectId) : Site → List Lookup
  | .borrowed k _ => [RegExpBirth.lookup k methodId,⟨methodId,key "call",.object callId⟩]
  | .bound k _ => [RegExpBirth.lookup k i,method i,RegExpBirth.lookup k i]

def typePath : Site → List Lookup
  | .borrowed k _ => [RegExpBirth.lookup k methodId]
  | .bound .. => intrinsic

def functionName := Assignments.ascii (SymbolRegistryScript.V.fn methodId).typeOf

theorem available : Resolved initial.heap intrinsic ∧ symbolLookup.Read initial.heap ∧
    (Lookup.mk methodId (key "call") (.object callId)).Read initial.heap ∧
    functionName = Assignments.ascii "function" :=
  ⟨resolved rfl,Lookup.read rfl,Lookup.read rfl,rfl⟩

end JsProof.Test262.RegExpCompileGuard
