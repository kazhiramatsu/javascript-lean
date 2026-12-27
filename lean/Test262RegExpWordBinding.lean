import Test262RegExpWordFrame

/-! A lexical helper accepts a primitive argument and replaces the
ordinary inherited exec method before creating a regular expression.
The only data available to the next helper invocation are this property
and the count of already issued fresh symbols. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.RegExpWord
open Objects
open Values (Datum)
open StringScripts (World getter)
open PrimitiveHome (key)

inductive Argument where
  | data (d : Datum)
  | symbol
  deriving Lean.ToExpr

def Argument.atom : Argument → StringScripts.Atom
  | .data d => .datum d
  | .symbol => .symbol none

structure Binding where
  handler : Objects.Value := intrinsic
  issued : Nat := 0

def Binding.realm (b : Binding) : StringFlags.Realm :=
  let r := RegExpIterator.initial
  let h := r.heap.setNode StringFlags.prototype (holder b.handler)
  {r with heap.extra.issued := b.issued,heap.nodes := h.nodes}

def Binding.argument (b : Binding) : Argument → Binding
  | .data d => ⟨.primitive d,b.issued⟩
  | .symbol => ⟨.symbol (13+b.issued),b.issued+1⟩

def Binding.evaluated (b : Binding) (a : Argument) : World :=
  {b.realm.heap with extra.issued := (b.argument a).issued}

structure Replaced (b : Binding) (a : Argument) (d : Binding) : Prop where
  input : StringScripts.atom a.atom b.realm.heap = some (d.handler,b.evaluated a)
  prototype : Get getter (b.evaluated a) RegExpIterator.globalId (key "RegExp")
    (.object RegExpIterator.globalId) 3 (.normal (.object StringMatchIterator.ctor),b.evaluated a)
  receiver : Get getter (b.evaluated a) StringMatchIterator.ctor (key "prototype")
    (.object StringMatchIterator.ctor) 3 (.normal (.object StringFlags.prototype),b.evaluated a)
  assigned : Objects.Set getter (b.evaluated a) StringFlags.prototype exec d.handler
    (.object StringFlags.prototype) 1 (.normal true,d.realm.heap)
  primitive : ∀ i, d.handler ≠ .object i
  fallback : Builtin d.handler
  fresh : a = .symbol → d.handler = .symbol (13+b.issued) ∧ d.issued = b.issued+1

theorem replaced (b : Binding) (a : Argument) : Replaced b a (b.argument a) := by
  cases a with
  | data d =>
    exact ⟨rfl,get_iff.mpr rfl,get_iff.mpr rfl,set_iff.mpr rfl,
      (by intro i eq;cases eq),.datum,by intro eq;cases eq⟩
  | symbol =>
    exact ⟨rfl,get_iff.mpr rfl,get_iff.mpr rfl,set_iff.mpr rfl,
      (by intro i eq;cases eq),.symbol,fun _ => ⟨rfl,rfl⟩⟩

theorem pristine : ({} : Binding).realm = RegExpIterator.initial := rfl

end JsProof.Test262.RegExpWord
