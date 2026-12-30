import Test262StringSplitFaultCall

/-! With an object separator both editions take GetMethod.
Calling @@split and obtaining undefined ends the entire operation.
The absent hook path produces a complete conversion trace. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitFault
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey symbolKey)

open Strings.Protocol (Input Executed)
open StringSplitOrder (Log uint)

def input (r : Objects.Value) (i : ObjectId) (lim : Objects.Value) : Input :=
  ⟨.split,r,.object i,lim⟩

def gate (ms : Methods) (r : Objects.Value) (i : ObjectId) (lim : Objects.Value) (h : World) :=
  Strings.Protocol.run .tc39_3009 (library ms) (input r i lim) h

theorem both (ok : gate ms r i lim h = some result) :
    ∀ ed, Executed ed (library ms) (input r i lim) h result := by
  intro ed
  apply Strings.Protocol.run_iff.mp
  cases ed <;> exact ok

def invoke (ms : Methods) (r : Objects.Value) (i : ObjectId) (lim : Objects.Value) (h : World) :
    Option (Log × ObjectId) := do
  let (.normal none,t) ← gate ms r i lim h | none
  let (tr,.throwValue (.object e)) ← Strings.SplitOrder.run uint (ops ms) t r (.object i) lim
    | none
  guard ((caught e).check tr.heap)
  return (tr,e)

def Invoked (ms : Methods) (r : Objects.Value) (i : ObjectId) (lim : Objects.Value)
    (h : World) (tr : Log) (e : ObjectId) :=
  ∃ t, (∀ ed, Executed ed (library ms) (input r i lim) h (.normal none,t)) ∧
    Strings.SplitOrder.Executed uint (ops ms) t r (.object i) lim tr (.throwValue (.object e)) ∧
    (caught e).Read tr.heap

theorem invoked (ok : invoke ms r i lim h = some (tr,e)) : Invoked ms r i lim h tr e := by
  obtain ⟨_,check,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next t =>
    obtain ⟨_,converted,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next =>
      obtain ⟨_,found,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact ⟨t,both check,Strings.SplitOrder.execute_iff.mp converted,
        RegExpMatch.Lookup.read (GeneratorMeta.guarded found)⟩
    next => cases rest
  next => cases rest

theorem before_separator {lim : Objects.Value} (defined : lim ≠ .undef)
    (first : Strings.toText (ops ms) h r = some (.normal s,t))
    (second : Strings.toNumber (ops ms) t lim = some (.throwValue e,u)) (sep : Objects.Value) :
    Strings.SplitOrder.run uint (ops ms) h r sep lim =
      some (⟨.throwValue e,u,[.text r (.normal s),.number lim (.throwValue e)]⟩,.throwValue e) := by
  rw [Strings.SplitOrder.run,Strings.SplitOrder.limit_throws defined first second]
  rfl

theorem before_zero {lim : Objects.Value} (defined : lim ≠ .undef)
    (first : Strings.toText (ops ms) h r = some (.normal s,t))
    (second : Strings.toNumber (ops ms) t lim = some (.normal Number.posZero,u))
    (third : Strings.toText (ops ms) u sep = some (.throwValue e,w)) :
    Strings.SplitOrder.run uint (ops ms) h r sep lim =
      some (⟨.throwValue e,w,[.text r (.normal s),.number lim (.normal Number.posZero),
        .text sep (.throwValue e)]⟩,.throwValue e) := by
  rw [Strings.SplitOrder.run,Strings.SplitOrder.separator_throws defined first second third]
  rfl

end JsProof.Test262.StringSplitFault
