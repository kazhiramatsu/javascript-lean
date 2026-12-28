import Test262RegExpBehindSlice
import Test262RegExpSweepBindings
import Test262GlobalNames

/-! One optional var binding in the projected fresh Script global
object. Hoisting precedes the initializer and the bound value can
then be observed through either Script goal. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBehind
open Objects
open Values (Text)
open PrimitiveHome (key)
open RegExpTemplate (text)
open RegExpSweep (start declare Declared vacant Written Read)
open TopLevel (globalWrite)
open StringScripts (World)

abbrev Init := Option (String × Base)
abbrev Binding := Option (String × Text)

def setup : Init → Option (Binding × World)
  | none => some (none,initial)
  | some (name,b) => do
    let e ← declare [key name] start
    if vacant e (key name) then
      let (s,h) ← subject b initial
      return (some (name,s),h)
    else none

inductive Bound : Init → Binding → World → Prop where
  | none : Bound none none initial
  | some : Declared [key name] start e → Evaluated b initial s h →
      Written e (key name) (text s) u → Read u (key name) (text s) →
      Bound (some (name,b)) (some (name,s)) h

theorem bound (ok : setup q = some (v,h)) : Bound q v h := by
  cases q with
  | none => cases ok;exact .none
  | some pair =>
    obtain ⟨name,b⟩ := pair
    rw [setup] at ok
    obtain ⟨e,decl,more⟩ := Assign.bind_some_iff.mp ok
    dsimp only at more
    split at more
    next ready =>
      obtain ⟨⟨s,w⟩,ran,last⟩ := Assign.bind_some_iff.mp more
      cases last
      obtain ⟨write,there⟩ := (RegExpSweep.vacant_bound ready).write (text s)
      exact .some (RegExpSweep.declared decl) (evaluated ran) write there.read
    next => cases more

inductive Input where
  | literal (b : Base)
  | variableName (name : String)
  deriving Lean.ToExpr

def resolve (v : Binding) (h : World) : Input → Option (Text × World)
  | .literal b => subject b h
  | .variableName name => do
    let (id,s) ← v
    if id = name then return (s,h) else none

inductive Resolved (h : World) : Binding → Input → Text → World → Prop where
  | literal : Evaluated b h s t → Resolved h v (.literal b) s t
  | variableName : Resolved h (some (name,s)) (.variableName name) s h

theorem resolved (ok : resolve v h i = some (s,t)) : Resolved h v i s t := by
  cases i with
  | literal => exact .literal (evaluated ok)
  | variableName name =>
    cases v with
    | none => cases ok
    | some pair =>
      obtain ⟨id,u⟩ := pair
      by_cases same : id = name
      · subst id
        simp only [resolve,Option.bind_eq_bind,Option.bind,ite_true] at ok
        cases ok
        exact .variableName
      · simp only [resolve,Option.bind_eq_bind,Option.bind,same,ite_false] at ok
        cases ok

end JsProof.Test262.RegExpBehind
