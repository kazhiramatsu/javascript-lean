import Test262RegExpCompileCoercionRealm

/-! The closed object's inherited @@toPrimitive lookup, the ordinary
toString call and its abrupt result use the existing conversion machinery.
The only admitted user method throws without writing RegExp slots. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileCoercion
open Objects
open RegExpRecompile (Machine)
open Objects.RegExpRecompile (Runtime Converted Exit Compiled compile compiled_iff)
open StringScripts (State operations)
open PrimitiveHome (key)

def convert (m : Machine) (v : Objects.Value) : Option (Converted RegExpCell.Rule State) := do
  let (c,t) ← Strings.toText operations m.heap v
  return (c,{m with heap := t})

def runtime : Runtime RegExpCell.Rule State :=
  {RegExpRecompile.runtime with coerce := convert}

theorem converted {m t : Machine} (ok : runtime.coerce m v = some (c,t)) :
    Strings.Coerced operations m.heap v .string operations.codec.asText (c,t.heap) ∧
      t.slots = m.slots := by
  obtain ⟨⟨_,_⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨Strings.coerce_iff.mp hit,rfl⟩

theorem pattern_first {m t : Machine} (branded : m.slots i = some p)
    (ordinary : m.slots j = none)
    (abrupt : Strings.Coerced operations m.heap (.object j) .string operations.codec.asText
      (.throwValue v,t.heap)) (unchanged : t.slots = m.slots) (flags : Objects.Value) :
    compile runtime m (.object i) (.object j) flags = some (.raised v,t) := by
  have req : Objects.RegExpRecompile.require m (.object i) = some i := by
    rw [Objects.RegExpRecompile.require,branded];rfl
  apply Objects.RegExpRecompile.pattern_abrupt (p := .object j) req ordinary
  change convert m (.object j) = _
  rw [convert,Strings.toText,Strings.coerce_iff.mpr abrupt]
  dsimp only [Bind.bind,Option.bind]
  rw [← unchanged]
  rfl

inductive Goal where
  | typeError | syntaxError | harness
  deriving Lean.ToExpr

def Goal.expected : Goal → RegExpMatch.Lookup
  | .typeError => RegExpRecompile.label "TypeError" RegExpSource.typeError
  | .syntaxError => RegExpRecompile.label "SyntaxError" RegExpRecompile.syntaxId
  | .harness => RegExpCompileCoercion.harness

def constructor (i : ObjectId) : RegExpMatch.Lookup := ⟨i,key "constructor",.object 5⟩

def caught (m : Machine) : Goal → Exit → Bool
  | .typeError,.typeError | .syntaxError,.syntaxError => true
  | .harness,.raised (.object i) => (constructor i).check m.heap
  | _,_ => false

inductive Caught (m : Machine) : Goal → Exit → Prop where
  | typeError : Caught m .typeError .typeError
  | syntaxError : Caught m .syntaxError .syntaxError
  | harness : (constructor i).Read m.heap → Caught m .harness (.raised (.object i))

theorem observed (ok : caught m g c = true) : Caught m g c := by
  cases g <;> cases c <;> try cases ok
  · exact .typeError
  · exact .syntaxError
  · rename_i v
    cases v with
    | object => exact .harness (RegExpMatch.Lookup.read ok)
    | _ => cases ok

def call (m : Machine) (i : ObjectId) (p f : Objects.Value) (g : Goal) : Option Machine := do
  let (c,t) ← compile runtime m (.object i) p f
  if caught t g c then some t else none

def Called (m : Machine) (i : ObjectId) (p f : Objects.Value) (g : Goal) (t : Machine) :=
  ∃ c, Compiled runtime m (.object i) p f (c,t) ∧ Caught t g c

theorem called (ok : call m i p f g = some t) : Called m i p f g t := by
  obtain ⟨⟨c,u⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
  dsimp only at done
  split at done
  next good => cases done;exact ⟨c,compiled_iff.mp hit,observed good⟩
  next => cases done

end JsProof.Test262.RegExpCompileCoercion
