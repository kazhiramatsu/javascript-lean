import Test262RegExpLiveCursorHook
import ObjectRegExpReloadDispatch

/-! The ordinary valueOf call returns a Number. Its script action
changes both the heap and RegExp slots. Projecting to the heap gives
the existing ToNumber trace with the same receiver and no arguments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLiveCursor
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpReload (Engine Ran)
open RegExpRecompile (scope original)
open Conversion (Operations)

def primitive (x : Hook) : Lookup := ⟨x.obj,StringScripts.primitiveKey,.undef⟩
def accessor (x : Hook) : Lookup := ⟨x.obj,Conversion.valueOfKey,.object x.fn⟩

def numeric (x : Hook) (m : Machine) (v : Objects.Value) : Option (Number × Machine) := do
  if decide (v = .object x.obj) && (primitive x).check m.heap && (accessor x).check m.heap then
    let t ← action x m
    return (.ofNat x.body.result,t)
  else none

def call (x : Hook) (m : Machine) (h : World) (fn recv : Objects.Value)
    (args : List Objects.Value) : Option (Outcome State Objects.Value) := do
  if fn = .object x.fn ∧ recv = .object x.obj ∧ args = [] then
    let t ← action x {m with heap := h}
    return (.normal (.primitive (.number (.ofNat x.body.result))),t.heap)
  else none

def operations (x : Hook) (m : Machine) : Operations State :=
  ⟨StringScripts.lookup,fun _ v => decide (v = .object x.fn),call x m⟩

def strings (x : Hook) (m : Machine) : Strings.Ops State :=
  {StringScripts.operations with conversion := operations x m}

def Converted (x : Hook) (m : Machine) (v : Objects.Value) (n : Number) (t : Machine) :=
  v = .object x.obj ∧ n = .ofNat x.body.result ∧ (primitive x).Read m.heap ∧
    (accessor x).Read m.heap ∧ Acted x m t ∧
    Strings.Coerced (strings x m) m.heap v .number (strings x m).codec.asNumber (.normal n,t.heap)

theorem converted (ok : numeric x m v = some (n,t)) : Converted x m v n t := by
  unfold numeric at ok
  split at ok
  next yes =>
    obtain ⟨both,b⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨eq,a⟩ := Bool.and_eq_true_iff.mp both
    obtain rfl := of_decide_eq_true eq
    obtain ⟨u,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    have sym := Lookup.read a
    have method := Lookup.read b
    have ran : call x m m.heap (.object x.fn) (.object x.obj) [] =
        some (.normal (.primitive (.number (.ofNat x.body.result))),t.heap) := by
      rw [call,ite_eq_left ⟨rfl,rfl,rfl⟩,hit]; rfl
    have number : Conversion.Ordinary (operations x m) m.heap x.obj .number
        (.normal (.primitive (.number (.ofNat x.body.result))),t.heap) :=
      .immediate (.called (out := (.normal (.primitive (.number (.ofNat x.body.result))),t.heap))
        (v := .object x.fn) (t := m.heap) (get_iff.mp method) (decide_eq_true rfl) ran)
    have prim : Conversion.Exotic.FromObject (operations x m)
        (strings x m).toPrimitive m.heap x.obj (some .number)
        (.normal (.primitive (.number (.ofNat x.body.result))),t.heap) :=
      .fallback (get_iff.mp sym) rfl number
    exact ⟨rfl,rfl,sym,method,acted hit,.value prim rfl⟩
  next => cases ok

def engine (x : Hook) (p : Parsed) : Engine RegExpCell.Rule State where
  io := {RegExpSteps.ops with getter := StringFlags.getter (scope x.id (original p))}
  numeric := numeric x
  rule
    | .units r => some r
    | .points _ => none

theorem fresh_rule {m : Machine} (ran : Ran (engine x p) m x.id s out) :
    ∃ v h n t code, Converted x {m with heap := h} v n t ∧
      RegExpRecompile.language.compile x.body.pattern (x.body.flags.getD []) = some code ∧
      t.slots x.id = some ⟨x.body.pattern,x.body.flags.getD [],code⟩ ∧
      RegExpReload.Resumed (engine x p) t x.id s n out := by
  obtain ⟨_,v,h,n,t,_,_,cast,resumed⟩ := ran
  have proof := converted cast
  obtain ⟨u,done,slots,_⟩ := proof.2.2.2.2.1
  obtain ⟨code,parsed,current⟩ := done.current
  exact ⟨v,h,n,t,code,proof,parsed,by rw [slots,current],resumed⟩

end JsProof.Test262.RegExpLiveCursor
