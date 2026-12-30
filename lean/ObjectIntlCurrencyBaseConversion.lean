import ObjectIntlNumberUnitVisit

/-!
A callback result of undefined is a supplied value whose spelling is the nine-letter string. The diagnostic evaluates + with the default hint before assert.throws evaluates its callback. The second conversion uses the string hint and skips valueOf.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CurrencyBase
open Values (Text)
open Options (ascii field)
open Locales (text)
open Conversion (toStringKey valueOfKey)

inductive Cell where
  | direct (s : Text)
  | object (result : Option Text)
  deriving Lean.ToExpr, Repr

def Cell.spelling : Cell → Text
  | .direct s => s
  | .object result => result.getD (ascii "undefined")

def Cell.value : Cell → Value
  | .direct s => text s
  | .object _ => .object 2

def Cell.raw : Cell → Value
  | .direct s => text s
  | .object r => (r.map text).getD .undef

inductive Action where
  | valueOf | toString
  deriving Lean.ToExpr, Repr, DecidableEq

abbrev Log := List Action
abbrev Memory := Heap Log

def Cell.events (hint : Bool) : Cell → Log
  | .direct _ => []
  | .object _ => if hint then [.toString] else [.valueOf,.toString]

def root : Object :=
  {properties:=[(valueOfKey,.data (.object 4) true false true)]}

def option (c : Cell) (money : Bool) : Options.Record.Bag :=
  let rest := [("currency",c.value)]
  if money then ("style",text (ascii "currency")) :: rest else rest

def nodes (c : Cell) (money : Bool) : List Object :=
  [root,Options.Record.table (option c money),
    {prototype:=some 0,properties:=[(toStringKey,.fresh (.object 3))]},
    {},{}]

def realm (c : Cell) (money : Bool) (prior : Log) : Memory := ⟨nodes c money,prior⟩

def reject : Calls Log := fun _ _ _ h => (.typeError,h)

def invoke (c : Cell) (h : Memory) (fn self : Value) (args : List Value) :
    Option (Outcome Log Value) :=
  match fn,self,args with
  | .object 4,.object 2,[] =>
    some (.normal self,{h with extra := h.extra ++ [.valueOf]})
  | .object 3,.object 2,[] =>
    some (.normal c.raw,{h with extra := h.extra ++ [.toString]})
  | _,_,_ => none

def conversion (c : Cell) : Conversion.Operations Log where
  get h i k := get reject h i k (.object i) 2
  callable _ fn := decide (fn = .object 3 ∨ fn = .object 4)
  call := invoke c

def ops (c : Cell) : Strings.Ops Log := ⟨Options.Range.codec,conversion c,11,fun _ _ => none⟩

def after (c : Cell) (m : Bool) (pre : Log) (hint : Bool) :=
  realm c m (pre ++ c.events hint)

def style (m : Bool) : NumberUnit.Style := if m then .money else .omitted

structure Converted (c : Cell) (m : Bool) (pre : Log) : Prop where
  styleRead : Get reject (realm c m pre) 1 (field "style") (.object 1) 2
    (.normal ((style m).slot.getD .undef),realm c m pre)
  codeRead : Get reject (realm c m pre) 1 (field "currency") (.object 1) 2
    (.normal c.value,realm c m pre)
  data : Strings.Coerced (ops c) (realm c m pre) c.value .string Options.Range.codec.asText
    (.normal c.spelling,after c m pre true)
  message : Conversion.Exotic.Converts (conversion c) 11 (realm c m pre) none c.value
    (.normal c.raw,after c m pre false)
  rendered : Options.Range.codec.asText c.raw = some (.normal c.spelling)

theorem primitive (c : Cell) m pre :
    Conversion.Exotic.Converts (conversion c) 11 (realm c m pre) (some .string) c.value
      (.normal c.raw,after c m pre true) := by
  apply Conversion.Exotic.run_iff.mp
  cases c with
  | direct => rw [after,Cell.events,List.append_nil];rfl
  | object r => cases r <;> rfl

theorem converted {c : Cell} (ok : Strings.allowed c.spelling = true) (m pre) :
    Converted c m pre := by
  have render : Options.Range.codec.asText c.raw = some (.normal c.spelling) := by
    cases c with
    | direct s =>
      change (if Strings.allowed s then some (Completion.normal s) else none) = _
      change Strings.allowed s = true at ok
      rw [ok];rfl
    | object r =>
      cases r with
      | none => rfl
      | some s =>
        change (if Strings.allowed s then some (Completion.normal s) else none) = _
        change Strings.allowed s = true at ok
        rw [ok];rfl
  refine ⟨get_iff.mpr ?_,get_iff.mpr ?_,.value (primitive c m pre) render,?_,render⟩
  · cases m <;> rfl
  · cases m <;> rfl
  · apply Conversion.Exotic.run_iff.mp
    cases c with
    | direct => rw [after,Cell.events,List.append_nil];rfl
    | object r =>
      rw [after,Cell.events]
      have inc : pre ++ [Action.valueOf,Action.toString] =
          (pre ++ [.valueOf]) ++ [.toString] := (List.append_assoc pre [.valueOf] [.toString]).symm
      rw [ite_eq_right (by decide),inc]
      cases r <;> rfl

end JsProof.Objects.Intl.CurrencyBase
