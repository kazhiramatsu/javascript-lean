import ObjectArrayJoinDispatch
import Test262RegExpNameCreate

/-! The fresh match array inherits its two string operations from
%Array.prototype%. Only the builtin join function is callable at
this closed site. Fallback and user code leave the fragment. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpOutput
open Objects
open Values (Text)
open StringScripts (World State proto getter)
open RegExpTemplate (text)
open ArrayJoin (joinKey)
open BoxedBrand (link)

def stringId := RegExpTemplate.initial.nodes.length
def joinId := stringId + 1

def initial : World :=
  let h := RegExpTemplate.initial
  let a := ((h.node 1).getD {}).put Conversion.toStringKey (link stringId)
  let fn := proto RegExpIterator.functionPrototype
  let t := h.setNode 1 (a.put joinKey (link joinId))
  {t with nodes := t.nodes ++ [fn,fn]}

def dispatch : ArrayJoin.Dispatch State where
  base := StringCalls.joinOps.base
  callable _ v := decide (v = .object joinId)
  call h f v args := match v,args with
    | .object i,[] => if f = .object joinId then
        (StringCalls.join h i).map (Outcome.map text)
      else none
    | _,_ => none
  intrinsic := .object 3

theorem available :
    get getter initial 0 Conversion.toStringKey (.object 0) 1 = some (.normal (.object 3),initial) ∧
    initial.node stringId = some (proto RegExpIterator.functionPrototype) ∧
    initial.node joinId = some (proto RegExpIterator.functionPrototype) ∧
    get getter initial 1 Conversion.toStringKey (.object 1) 1 =
      some (.normal (.object stringId),initial) ∧
    get getter initial 1 joinKey (.object 1) 1 = some (.normal (.object joinId),initial) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem select_join (h : World) :
    dispatch.select h (.object joinId) = .object joinId := by
  change (if decide (Objects.Value.object joinId = .object joinId) then _ else _) = _
  rw [decide_eq_true rfl]
  rfl

theorem only_join (ok : dispatch.call h (dispatch.select h f) (.object i) [] =
    some (.normal v,t)) :
    f = .object joinId ∧ ∃ s o cost, v = text s ∧ h.node i = some o ∧
    ArrayJoin.Executes StringCalls.joinOps h (.object i) .undef (.normal s,t) cost ∧
    cost ≤ o.properties.length := by
  by_cases same : f = .object joinId
  · subst f
    rw [select_join] at ok
    change (if Objects.Value.object joinId = .object joinId then
      (StringCalls.join h i).map (Outcome.map text) else none) = _ at ok
    rw [ite_eq_left rfl] at ok
    cases hit : StringCalls.join h i with
    | none => rw [hit] at ok;cases ok
    | some answer =>
      obtain ⟨c,u⟩ := answer
      rw [hit] at ok
      cases c with
      | typeError | throwValue => cases ok
      | normal s =>
        cases ok
        obtain ⟨o,cost,node,ran,small⟩ := StringCalls.joined hit
        exact ⟨rfl,s,o,cost,rfl,node,ran,small⟩
  · have diff : dispatch.select h f = .object 3 := by
      have no : ¬dispatch.callable h f = true := fun eq => same (of_decide_eq_true eq)
      rw [ArrayJoin.Dispatch.select,ite_eq_right no]
      rfl
    rw [diff] at ok
    have neq : Objects.Value.object 3 ≠ .object joinId := by decide
    change (if Objects.Value.object 3 = .object joinId then
      (StringCalls.join h i).map (Outcome.map text) else none) = _ at ok
    rw [ite_eq_right neq] at ok
    cases ok

end JsProof.Test262.RegExpOutput
