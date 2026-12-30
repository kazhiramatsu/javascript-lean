import Test262StringAtPrimitiveFunction

/-! The two method reads refer to the same standard function.
For the array expression, ArrayCreate with zero elements is shared
with the empty spread of constructor arguments. Conversion goes
through the ordinary array join on that fresh receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.StringAtPrimitive
open Objects
open Values (Datum Text)
open StringScripts (World State)
open StringFunctionText (start fn heap)
open CallableNumeric (Marked)

open PrimitiveHome (key)
open StringScripts (getter)

def functionText := Assignments.ascii "function"

def builtin (v : Objects.Value) := StringCalls.methods.any (fun m => decide (v = m.value))

def typeofMethod := if builtin method.value then functionText else Assignments.ascii "object"

structure Typeof : Prop where
  global : Get getter start 36 (key "String") (.object 36) 1 (.normal (.object 35),start)
  proto : Get getter start 35 (key "prototype") (.object 35) 1 (.normal (.object 13),start)
  member : StringCalls.Lookup start method (.object 13) start
  reference : Properties.Method.mk ["String","prototype"] method.name method.name method.arity ∈
    Properties.standard "String"
  callable : builtin method.value = true
  result : typeofMethod = functionText

theorem available : Typeof :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,StringCalls.looked rfl,StringCalls.specified _,rfl,rfl⟩

inductive Value where
  | plain (d : Datum)
  | empty
  deriving Lean.ToExpr

def prepare : Value → Option (Objects.Value × World)
  | .plain d => some (.primitive d,start)
  | .empty => StringCalls.array [] start

inductive Prepared : Value → Objects.Value → World → Prop where
  | plain : Prepared (.plain d) (.primitive d) start
  | array : Arrays.literal (some 1) [] = some o →
      Arrays.Constructs (some 1) [] (some o) →
      StringScripts.fresh start o = (v,h) → Prepared .empty v h

theorem prepared (ok : prepare x = some (v,h)) : Prepared x v h := by
  cases x with
  | plain => cases ok; exact .plain
  | empty =>
    obtain ⟨o,made,fresh⟩ := StringCalls.constructed (xs:=[]) ok
    have literal := made.run
    rw [Arrays.construct_items (by rintro ⟨_,eq⟩;cases eq)] at literal
    exact .array literal made fresh.symm

def run (s : Text) (x : Value) := do
  let (v,h) ← prepare x
  (method.plan (string s) [v]).run StringCalls.ops h

def Evaluated (s : Text) (x : Value) (tr : Strings.Trace State) :=
  ∃ v h, Prepared x v h ∧ Strings.Executes StringCalls.ops h (method.plan (string s) [v]) tr

theorem evaluated (ok : run s x = some tr) : Evaluated s x tr := by
  unfold run at ok
  obtain ⟨⟨_,_⟩,init,result⟩ := Assign.bind_some_iff.mp ok
  exact ⟨_,_,prepared init,Strings.run_iff.mp result⟩

end JsProof.Test262.StringAtPrimitive
