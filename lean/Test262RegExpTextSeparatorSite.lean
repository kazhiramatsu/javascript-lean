import ObjectRegExpContextEntry
import Test262RegExpSplitRealm
import Test262StringSplit
import Test262RegExpInvalidControlCtor

/-! A closed regexp separator can be a literal or a primitive
string construction. The cloned matcher will be compiled with y
added to the original flags. No u, v, i, m, s or d is admitted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpTextSeparator
open Objects
open StringScripts (World State getter)
open Values (Text)
open StringFlags (Realm create)
open RegExpContext (Literal)
open Objects.RegExpContext (Rule)
open RegExpConstructor (Converted raw zero)
open RegExpModifier (ctorName proto)

def methodId := RegExpSplitRealm.initial.nodes.length

def initial : World :=
  let h := RegExpSplitRealm.initial
  let str := (h.node 13).getD {}
  let array := (h.node 1).getD {}
  let method := StringScripts.proto RegExpIterator.functionPrototype
  let t := h.setNode 13 (str.put StringSplit.splitKey (BoxedBrand.link methodId))
  let u := t.setNode 1 (array.put SpeciesConstructor.ctorKey (BoxedBrand.link RegExpOperand.arrayCtor))
  (u.allocate method).2

structure Source where
  pattern : Text
  global : Bool
  construct : Bool
  deriving Lean.ToExpr, Repr

def Source.flags (x : Source) : Text := if x.global then [103] else []

def Source.cloneFlags (x : Source) :=
  RegExpSplit.sticky (RegExpFlags.canonical x.flags RegExpFlags.order)

def clone (x : Source) (p : Literal) : Rule := {p.rule with global := x.global,sticky := true}

theorem sticky (x : Source) (p : Literal) : x.cloneFlags =
    (if x.global then [103,121] else [121]) ∧
    (clone x p).sticky = true ∧ (clone x p).global = x.global ∧
    (clone x p).body = p.rule.body ∧ (clone x p).count = p.rule.count ∧
    (clone x p).modes = p.rule.modes := by
  cases x with
  | mk pattern global construct => cases global <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def patternValue (x : Source) := Objects.Value.primitive (.text x.pattern)
def flagsValue (x : Source) :=
  if x.construct && !x.global then Objects.Value.undef else .primitive (.text x.flags)

def make (x : Source) (h : World) : Option (Literal × ObjectId × Realm) := do
  if (!x.construct || ctorName.check h) && proto.check h then
    let p ← RegExpInvalidControl.compile x.pattern
    return (p,create ⟨h,{}⟩ x.flags)
  else none

structure Created (x : Source) (h : World) (p : Literal) (i : ObjectId) (r : Realm) : Prop where
  ctor : x.construct = true → ctorName.Read h ∧
    StringFlags.isRegExp {} h (patternValue x) = some (.normal false,h)
  prototype : proto.Read h
  fresh : h.node i = none
  allocated : ∃ t, h.allocate (raw StringFlags.prototype) = (i,t) ∧
    t.node i = some (raw StringFlags.prototype) ∧
    Converted (RegExpMatch.nativeOps {} 0 none) t (patternValue x) (.normal x.pattern,t) ∧
    Converted (RegExpMatch.nativeOps {} 0 none) t (flagsValue x) (.normal x.flags,t) ∧
    RegExpInvalidControl.Parsed x.pattern p ∧ StringFlags.legal x.flags = true ∧
    Objects.Set getter t i RegExpExec.lastKey zero (.object i) 3 (.normal true,r.heap)
  brand : StringFlags.original r.scope i = some x.flags
  receiver : r.heap.node i = some StringFlags.literal

theorem created (ok : make x h = some (p,i,r)) : Created x h p i r := by
  unfold make at ok
  split at ok
  next path =>
    obtain ⟨ctor,base⟩ := Bool.and_eq_true_iff.mp path
    obtain ⟨q,compiled,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    have alloc := StringFlags.fresh ⟨h,{}⟩ x.flags
    obtain ⟨small,parsed⟩ := RegExpInvalidControl.parsed_pattern compiled
    let t := (h.allocate (raw StringFlags.prototype)).2
    refine ⟨?_,RegExpMatch.Lookup.read base,alloc.1,
      ⟨t,rfl,h.node_allocate _,
        RegExpConstructor.convert_iff.mp (Strings.MatchCreation.primitive small _ t),?_,parsed,?_,
        RegExpConstructor.set_zero h _ getter 2⟩,alloc.2.2.1,alloc.2.1⟩
    · intro yes
      rw [yes] at ctor
      exact ⟨RegExpMatch.Lookup.read ctor,rfl⟩
    · unfold flagsValue Source.flags
      cases x.global <;> cases x.construct <;> exact RegExpConstructor.convert_iff.mp rfl
    · unfold Source.flags
      cases x.global <;> rfl
  next => cases ok

end JsProof.Test262.RegExpTextSeparator
