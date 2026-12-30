import ObjectIntlGroupingOption
import ObjectIntlResultField
import ObjectIntlLanguageEntry
import ObjectIntlRelativeCoercion

/-!
Separate absent, explicit undefined, truthy and falsy useGrouping values.
Only the truthy branch after the literal true check calls ToString.
Use all prior NumberFormat option reads, but stop before signDisplay on
the first illegal string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.GroupingOptions
open Values (Text)
open Options (ascii)
open Digits.Access (Entries literal peek)
open GroupDigits (Mode)
open Grouping (result)

inductive Input where
  | omitted | undef | flag (b : Bool) | null | zero | amount | empty | string (s : Text)
  deriving Repr, Lean.ToExpr, DecidableEq

def Input.value : Input → Value
  | .omitted | .undef => .undef
  | .null => .primitive .null
  | .zero => .primitive (.number .posZero)
  | .amount => .primitive (.number (.ofNat 42))
  | .flag b => .primitive (.flag b)
  | .empty => .object Relative.Literal.empty.id
  | .string s => .primitive (.text s)

def Input.spelling : Input → Text
  | .amount => ascii "42"
  | .empty => ascii "[object Object]"
  | .string s => s
  | _ => []

def Input.needsText (v : Input) := v.value ≠ .undef ∧ v.value ≠ ArrayCallback.boolean true ∧
  ArrayCallback.truth v.value = true

def entries (compact : Bool) (x : Input) : Entries :=
  let head : Entries := if compact then [("notation",Sign.string "compact")] else []
  match x with
  | .omitted => head
  | _ => head ++ [("useGrouping",x.value)]

def bag (c x) := literal (entries c x)

theorem lookup (c : Bool) (x : Input) :
    peek (bag c x) "useGrouping" = x.value ∧
    peek (bag c x) "notation" = (if c then Sign.string "compact" else .undef) := by
  cases c <;> cases x <;> exact ⟨rfl,rfl⟩

def resolve (c : Bool) (x : Input) := Grouping.get c x.value x.spelling

def schedule : Option Mode → List String
  | none => Digits.Access.before ++ Digits.Access.rest ++ ["compactDisplay","useGrouping"]
  | some _ => Options.names .number

theorem stops : schedule none ++ ["signDisplay"] = Options.names .number := rfl

def finish (h : Heap Unit) (proto : ObjectId) : Option Mode → Outcome Unit Value
  | none => LocaleEntry.range proto h
  | some m =>
    let v := result m
    let (i,t) := h.allocate (ResultField.slot "useGrouping" (some v))
    (.normal (.object i),t)

structure Resolved (c : Bool) (x : Input) (m : Option Mode) : Prop where
  grouping : Grouping.Selected c x.value x.spelling m
  source : peek (bag c x) "useGrouping" = x.value
  order : ∀ call : Calls Unit, Digits.Access.Walk call ⟨[{},bag c x],()⟩ 1 (bag c x) (schedule m)
  returned : ∀ y, m = some y → ResultField.Fresh "useGrouping" (some (result y))
  rejected : m = none → x.needsText ∧
    (∀ h : Heap Unit, ∀ proto,
      let (done,t) := finish h proto m
      done = .throwValue (.object h.nodes.length) ∧
      h.node h.nodes.length = none ∧ t.node h.nodes.length = some {prototype:=some proto})

theorem resolved (c x) : Resolved c x (resolve c x) := by
  refine ⟨Grouping.selected ..,(lookup c x).1,
    fun call => Digits.Access.walk call rfl rfl (Digits.Access.plain _) _,
    fun _ _ => ResultField.fresh _ _,?_⟩
  intro none
  obtain ⟨d,t,y,_⟩ := Grouping.invalid none
  rw [none]
  exact ⟨⟨d,t,y⟩,fun h proto => ⟨rfl,Heap.allocate_fresh h {prototype:=some proto},
    Heap.node_allocate h {prototype:=some proto}⟩⟩

end JsProof.Objects.Intl.GroupingOptions
