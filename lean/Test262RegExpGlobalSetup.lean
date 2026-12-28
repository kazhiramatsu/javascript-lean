import ObjectRegExpFlagTrace
import Test262RegExpAttributes
import Test262RegExpInvocation

/-! Create the custom exec closure once and install it on successive
literals. Object.defineProperty receives only writable, without an
explicit value. Initializer order and all property writes persist. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGlobal
open Objects
open Values (Datum Text)
open RegExpIterator (functionPrototype)
open RegExpMatch (resolve Resolved resolved)
open RegExpMatchReject (put written)
open StringScripts (State World proto getter)
open PrimitiveHome (key)
open RegExpFlags (Flag)
open RegExpExec (execKey)

structure Function where
  counter : String
  item : Text
  deriving Lean.ToExpr

structure Receiver where
  id : ObjectId
  source : RegExpSyntax.Literal

def Receiver.scope (r : Receiver) : StringFlags.Scope := {slots := [(r.id,r.source.flags)]}

structure Frame where
  heap : World
  receiver : Option Receiver

def begin (h : World) := h.allocate (proto functionPrototype)

def writable (h : World) := RegExpMatch.fields h [(key "writable",.datum (.flag true))]

def enable (r : Receiver) (h : World) (f : Flag) : Option World := do
  if resolve h RegExpAttributes.method then
    let (j,u) ← writable h
    let (.normal (.object i),t) ← Properties.defineProperty .object (StringFlags.hooks r.scope)
      u 3 (.object r.id) f.key (.object j) | none
    if i = r.id then return t else none
  else none

def Enabled (r : Receiver) (h : World) (f : Flag) (t : World) :=
  Resolved h RegExpAttributes.method ∧ ∃ j u, writable h = some (j,u) ∧
    Properties.defineProperty .object (StringFlags.hooks r.scope)
      u 3 (.object r.id) f.key (.object j) = some (.normal (.object r.id),t)

theorem enabled (ok : enable r h f = some t) : Enabled r h f t := by
  unfold enable at ok
  split at ok
  next present =>
    obtain ⟨⟨j,u⟩,created,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨code,w⟩,run,done⟩ := Assign.bind_some_iff.mp rest
    cases code with
    | typeError | throwValue => cases done
    | normal v =>
      cases v with
      | symbol | primitive => cases done
      | object i =>
        dsimp only at done
        split at done
        next eq =>
          subst i;cases done
          exact ⟨resolved present,j,u,created,run⟩
        next => cases done
  next => cases ok

def assign (fn : ObjectId) (r : Receiver) (h : World) := put h r.id execKey (.object fn)

def create (fn : ObjectId) (h : World) (source : RegExpSyntax.Literal) : Option Frame := do
  let (c,t) := RegExpCursor.create source h
  let r : Receiver := ⟨c.id,source⟩
  let u ← assign fn r t
  return ⟨← enable r u .global,some r⟩

def Created (fn : ObjectId) (h : World) (source : RegExpSyntax.Literal) (x : Frame) :=
  ∃ c t u, RegExpCursor.create source h = (c,t) ∧
    Objects.Set getter t c.id execKey (.object fn) (.object c.id) 3 (.normal true,u) ∧
    Enabled ⟨c.id,source⟩ u .global x.heap ∧ x.receiver = some ⟨c.id,source⟩

theorem created (ok : create fn h source = some x) : Created fn h source x := by
  unfold create at ok
  dsimp only at ok
  obtain ⟨u,set,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,define,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨_,_,u,rfl,written set,enabled define,rfl⟩

inductive Operand where
  | constant (d : Datum)
  | symbol (kind : RegExpProtocol.Kind)
  | object
  deriving Lean.ToExpr

def evaluate (h : World) : Operand → Option (Objects.Value × World)
  | .constant d => some (.primitive d,h)
  | .symbol k => if resolve h k.name then some (.symbol k.symbol.id,h) else none
  | .object => some (StringScripts.fresh h (proto 0))

inductive Evaluated (h : World) : Operand → Objects.Value → World → Prop where
  | constant : Evaluated h (.constant d) (.primitive d) h
  | symbol : Resolved h k.name → Evaluated h (.symbol k) (.symbol k.symbol.id) h
  | object : h.allocate (proto 0) = (i,t) → h.node i = none → Evaluated h .object (.object i) t

theorem evaluated (ok : evaluate h operand = some (v,t)) : Evaluated h operand v t := by
  cases operand with
  | constant => cases ok;exact .constant
  | symbol k =>
    rw [evaluate] at ok
    split at ok
    next path => cases ok;exact .symbol (resolved path)
    next => cases ok
  | object => cases ok;exact .object rfl (h.allocate_fresh (proto 0))

def store (h : World) (r : Receiver) (f : Flag) (operand : Operand) : Option World := do
  let (v,u) ← evaluate h operand
  put u r.id f.key v

def Stored (h : World) (r : Receiver) (f : Flag) (operand : Operand) (t : World) :=
  ∃ v u, Evaluated h operand v u ∧
    Objects.Set getter u r.id f.key v (.object r.id) 3 (.normal true,t)

theorem stored (ok : store h r f operand = some t) : Stored h r f operand t := by
  obtain ⟨⟨v,u⟩,eval,write⟩ := Assign.bind_some_iff.mp ok
  exact ⟨v,u,evaluated eval,written write⟩

end JsProof.Test262.RegExpGlobal
