import ObjectGlobalBindingRules
import Test262GlobalNames
import Test262RegExpTemplateFactory

/-! Lexical Script declarations. Install all cells before evaluation,
then initialize them in source order. Neither kind of binding writes
a global property. Both modes read the initialized value directly. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTrack
open Objects
open TopLevel (Env)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open StringScripts (World)

def kind (fixed : Bool) : TopLevel.Kind := if fixed then .constant else .mutable

def declare (fixed : Bool) : List String → Env → Option Env
  | [],e => some e
  | name :: rest,e => do
    guard (Realm.scriptIdentifier name)
    let next ← e.declare (.script false) (key name) (kind fixed)
    declare fixed rest next

inductive Declared (strict fixed : Bool) : List String → Env → Env → Prop where
  | nil : Declared strict fixed [] e e
  | cons : Realm.scriptIdentifier name = true →
      e.declare (.script strict) (key name) (kind fixed) = some next →
      Declared strict fixed rest next out →
      Declared strict fixed (name :: rest) e out

theorem declared (strict : Bool) (ok : declare fixed names e = some out) :
    Declared strict fixed names e out := by
  induction names generalizing e with
  | nil => cases ok;exact .nil
  | cons name rest ih =>
    rw [declare] at ok
    obtain ⟨_,checked,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,cell,tail⟩ := Assign.bind_some_iff.mp more
    unfold guard at checked
    split at checked
    next valid =>
      refine .cons valid ?_ (ih tail)
      cases fixed <;> exact cell
    next => cases checked

def start (h : World) (fixed : Bool) (names : List String) : Option Env := do
  let g ← h.node globalId
  declare fixed names ⟨g,[]⟩

def Started (h : World) (strict fixed : Bool) (names : List String) (e : Env) :=
  ∃ g, h.node globalId = some g ∧ Declared strict fixed names ⟨g,[]⟩ e

theorem started (strict : Bool) (ok : start h fixed names = some e) :
    Started h strict fixed names e := by
  obtain ⟨g,global,done⟩ := Assign.bind_some_iff.mp ok
  exact ⟨g,global,declared strict done⟩

theorem initialized {e next : Env} (strict : Bool) (ok : e.initialize k v = some next) :
    e.target = next.target ∧ e.read (.script strict) k = none ∧
      next.read (.script strict) k = some v := by
  unfold Env.initialize at ok
  cases hit : TopLevel.find k e.locals with
  | none => rw [hit] at ok;cases ok
  | some c =>
    obtain ⟨old,w⟩ := c
    rw [hit] at ok
    cases old with
    | some => cases ok
    | none =>
      cases ok
      exact ⟨rfl,by unfold Env.read;rw [hit],TopLevel.read_head ..⟩

end JsProof.Test262.RegExpTrack
