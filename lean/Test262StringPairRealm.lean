import Test262StringCreationRun
import ObjectInvoke
import Test262GeneratorMetaEval

/-!
ECMA-262 16th edition §§7.3.3, 10.4.3, 13.5.3, 22.1.1.1. Strict Script code and ordinary Script code share the same pristine String realm. A declaration binds its result after evaluating its initializer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringPair
open Values (Text Number)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (ObjectId Key)
open StringScripts (World getter)
open StringCreation (strictText typeName realm)

/-- Only GetV is needed. Its read retains the post-coercion heap and
the original receiver. No client invokes either placeholder hook. -/
def reads : Objects.Invocation.Operations StringScripts.State where
  realm := StringCreation.boxes
  get h i k v := Objects.get getter h i k v 3
  callable _ _ := false
  call _ _ _ _ := none

def property (h : World) (v : V) (k : Key) : Option (V × World) := do
  let (.normal a,t) ← Objects.Invocation.getV reads h v k | none
  pure (a,t)

def ReadProperty (h : World) (v : V) (k : Key) (out : V × World) : Prop :=
  ∃ i t, Objects.Lineage.coerce reads.realm h v = some (.normal i,t) ∧
    Objects.Get getter t i k v 3 (.normal out.1,out.2)

theorem property_iff : property h v k = some out ↔ ReadProperty h v k out := by
  constructor
  · intro ok
    obtain ⟨⟨c,t⟩,hit,done⟩ := unpack ok
    cases c with
    | typeError | throwValue => cases done
    | normal a =>
      cases done
      cases Objects.Invocation.getV_iff.mp hit with
      | property coerced get => exact ⟨_,_,coerced,Objects.get_iff.mpr get⟩
  · rintro ⟨i,t,coerced,get⟩
    exact repack (Objects.Invocation.getV_iff.mpr (.property coerced (Objects.get_iff.mp get))) rfl

inductive Init where
  | text (s : Text)
  | concat (s t : Text)
  | construct (arg : Option Text)
  deriving Lean.ToExpr

def ctor (a : Option Text) : StringCreation.Invocation :=
  ⟨true,match a with | none => .missing | some s => .value (.text s)⟩

def evaluate (h : World) : Init → Option (V × World)
  | .text s => some (.primitive (.text s),h)
  | .concat s t => some (.primitive (.text (s ++ t)),h)
  | .construct a => do
    let (.normal (.object i),t) ← StringCreation.invoke h (ctor a) | none
    pure (.object i,t)

inductive Evaluated (h : World) : Init → V × World → Prop where
  | text : Evaluated h (.text s) (.primitive (.text s),h)
  | concat : Evaluated h (.concat s t) (.primitive (.text (s ++ t)),h)
  | construct : StringCreation.Invoked h (ctor a) (.normal (.object i),t) →
      Evaluated h (.construct a) (.object i,t)

theorem evaluate_iff : evaluate h init = some out ↔ Evaluated h init out := by
  constructor
  · intro ok
    cases init with
    | text => cases ok; exact .text
    | concat => cases ok; exact .concat
    | construct a =>
      obtain ⟨⟨c,t⟩,made,done⟩ := unpack ok
      cases c with
      | typeError | throwValue => cases done
      | normal v =>
        cases v with
        | primitive | symbol => cases done
        | object i =>
          cases done
          exact .construct (StringCreation.invoke_iff.mp made)
  · intro ok
    cases ok with
    | text | concat => rfl
    | construct made =>
      rw [evaluate,StringCreation.invoke_iff.mpr made]; rfl

abbrev Env := List (String × V)

inductive Operand where
  | name (x : String)
  | access (x field : String)
  | kind (x : String)
  | literal (s : Text)
  | count (n : Nat)
  | global
  deriving Lean.ToExpr

def operand (e : Env) (h : World) : Operand → Option (V × World)
  | .name x => do pure (← e.lookup x,h)
  | .access x field => do property h (← e.lookup x) (key field)
  | .kind x => do pure (.primitive (.text (← typeName h (← e.lookup x))),h)
  | .literal s => some (.primitive (.text s),h)
  | .count n => some (num n,h)
  | .global => property h (.object 36) (key "String")

inductive Obtained (e : Env) (h : World) : Operand → V × World → Prop where
  | name : e.lookup x = some v → Obtained e h (.name x) (v,h)
  | access : e.lookup x = some v → ReadProperty h v (key field) out →
      Obtained e h (.access x field) out
  | kind : e.lookup x = some v → typeName h v = some s →
      Obtained e h (.kind x) (.primitive (.text s),h)
  | literal : Obtained e h (.literal s) (.primitive (.text s),h)
  | count : Obtained e h (.count n) (num n,h)
  | global : ReadProperty h (.object 36) (key "String") out → Obtained e h .global out

theorem operand_iff : operand e h op = some out ↔ Obtained e h op out := by
  constructor
  · intro ok
    cases op with
    | name =>
      obtain ⟨v,hit,done⟩ := unpack ok
      cases done
      exact .name hit
    | access =>
      obtain ⟨v,hit,get⟩ := unpack ok
      exact .access hit (property_iff.mp get)
    | kind =>
      obtain ⟨v,hit,rest⟩ := unpack ok
      obtain ⟨s,test,done⟩ := unpack rest
      cases done
      exact .kind hit test
    | literal => cases ok; exact .literal
    | count => cases ok; exact .count
    | global => exact .global (property_iff.mp ok)
  · intro ok
    cases ok with
    | name hit => rw [operand,hit]; rfl
    | access hit get => rw [operand,hit]; exact property_iff.mpr get
    | kind hit test => exact repack hit (repack test rfl)
    | literal | count => rfl
    | global get => exact property_iff.mpr get

end JsProof.Test262.StringPair
