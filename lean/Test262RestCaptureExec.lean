import Test262RestCaptureWrite

/-!
The arrow clients do not allocate an arguments object. A function with a binding rest element does allocate one and has no parameter map, independent of strictness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RestCapture
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken numberToken tight)
open ArrayScripts (Realm arrayProto arrayCtor)
open Objects.Assign (lengthKey indexKey)
open Objects.FunctionDispatch (Request)
open RestArguments (deny root global initial packed object cell Captured capture numbers number message same)
open Arguments.Apply (Items Listed)

structure Mutation where
  a : Nat
  b : Nat
  extra : List Nat
  first : Nat
  second : Nat
  expected : Nat
  tail : List Nat
  deriving Repr, Lean.ToExpr

def functionKey := key "f"
def ordinary := (FunctionNew.ordinary initial "f" 1).2
def ready := ordinary.setNode global (root.put functionKey (TopLevel.varProperty (.object 9)))

def Mutation.live (p : Mutation) := num p.a :: num p.b :: p.extra.map num

def Mutation.check (p : Mutation) :=
  decide (p.live.length ≤ Arrays.maxLength) && decide (p.a = p.expected) &&
    decide (p.b::p.extra = p.tail)

def Mutation.Ran (strict : Bool) (p : Mutation) :=
  let args := Arguments.visible 0 p.live
  let h := (ready.allocate args).2
  let rest := num p.b :: p.extra.map num
  let t := packed h rest
  GlobalVar.FunctionBound global deny ordinary functionKey 9 ready ∧
  Get deny ready global functionKey (.object global) 1 (.normal (.object 9),ready) ∧
  (CallTarget.call global strict 9 .absent p.live).args = p.live ∧
  h.node 10 = some args ∧ Listed deny h 10 p.live ∧
  Captured h 1 p.live rest 11 t ∧
  Mutated strict t 10 11 (num p.a) (num p.b) (p.extra.map num) (num p.first) (num p.second) ∧
  p.a = p.expected ∧ rest = p.tail.map num

theorem mutation (strict : Bool) (ok : Mutation.check p = true) : p.Ran strict := by
  obtain ⟨both,tail⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨small,head⟩ := Bool.and_eq_true_iff.mp both
  have room : p.live.length ≤ Arrays.maxLength := of_decide_eq_true small
  have eq : p.b :: p.extra = p.tail := of_decide_eq_true tail
  let args := Arguments.visible 0 p.live
  let h := (ready.allocate args).2
  let rest := num p.b :: p.extra.map num
  have made : h.node 10 = some args := ready.node_allocate args
  have keep : (packed h rest).node 10 = some args := Heap.allocate_preserves made (object rest)
  have arr : (packed h rest).node 11 = some (object rest) := h.node_allocate _
  have fits : rest.length ≤ Arrays.maxLength := Nat.le_trans (Nat.le_succ _) room
  exact ⟨GlobalVar.functionBound _ rfl,get_iff.mpr rfl,rfl,made,Arguments.Apply.visible_list made room _,
    capture h 1 p.live fits,mutated strict keep arr (by decide) room _ _,of_decide_eq_true head,
    congrArg (List.map num) eq⟩

def arrowKey := key "fn"
def reserved := initial.setNode global (root.put arrowKey (TopLevel.varProperty .undef))
def closure := GeneratorMeta.fn 1 "fn" 2
def created := (reserved.allocate closure).2
def installed := created.setNode global (root.put arrowKey (TopLevel.varProperty (.object 8)))
def inlineClosure := GeneratorMeta.fn 1 "" 0

def Declared (strict : Bool) :=
  GlobalVar.Introduced global strict initial arrowKey reserved ∧
  created.node 8 = some closure ∧ closure.own (key "prototype") = none ∧
  GlobalVar.Placed global deny strict created arrowKey (.object 8) installed ∧
  Get deny installed global arrowKey (.object global) 1 (.normal (.object 8),installed)

theorem arrows (strict : Bool) : Declared strict :=
  ⟨GlobalVar.introduced rfl strict,rfl,rfl,GlobalVar.placed _ rfl strict,get_iff.mpr rfl⟩

structure Arrow where
  immediate : Bool
  actuals : List Nat
  expected : List Nat
  deriving Repr, Lean.ToExpr

def Arrow.before (p : Arrow) : Realm :=
  if p.immediate then (installed.allocate inlineClosure).2 else installed

def Arrow.count (p : Arrow) := if p.immediate then 0 else 2
def Arrow.values (p : Arrow) := p.actuals.map num
def Arrow.result (p : Arrow) := p.values.drop p.count

def Arrow.check (p : Arrow) :=
  decide (p.result.length ≤ Arrays.maxLength) && decide (p.result = p.expected.map num)

def Arrow.Ran (p : Arrow) :=
  let h := p.before
  let t := packed h p.result
  h.node (if p.immediate then 9 else 8) = some (if p.immediate then inlineClosure else closure) ∧
  Captured h p.count p.values p.result h.nodes.length t ∧
  Compared t h.nodes.length p.result (p.expected.map num)

theorem arrow {p : Arrow} (ok : p.check = true) : p.Ran := by
  obtain ⟨small,same⟩ := Bool.and_eq_true_iff.mp ok
  have room : p.result.length ≤ Arrays.maxLength := of_decide_eq_true small
  have got := capture p.before p.count p.values room
  refine ⟨?_,got,compared got.2.1.2.1 room (of_decide_eq_true same)⟩
  unfold Arrow.before
  cases p.immediate <;> rfl

inductive Program where
  | change (p : Mutation)
  | arrows (ps : List Arrow)
  deriving Repr, Lean.ToExpr

def approved : Program → Bool
  | .change p => p.check
  | .arrows [] => false
  | .arrows (p::ps) => p.check && ps.all Arrow.check

def Observed (strict : Bool) (p : Program) :=
  approved p = true ∧
  match p with
  | .change m => m.Ran strict
  | .arrows ps => Declared strict ∧ ps ≠ [] ∧ ∀ a ∈ ps, a.Ran

theorem evaluated (strict : Bool) (ok : approved p = true) : Observed strict p := by
  refine ⟨ok,?_⟩
  cases p with
  | change => exact mutation strict ok
  | arrows ps =>
    have all : ∀ (xs : List Arrow), xs.all Arrow.check = true → ∀ a ∈ xs, a.Ran := by
      intro xs
      induction xs with
      | nil => intro _ a h; cases h
      | cons b bs ih =>
        intro yes a h
        obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp yes
        cases h with
        | head => exact arrow head
        | tail _ h => exact ih tail _ h
    cases ps with
    | nil => cases ok
    | cons p ps => exact ⟨arrows strict,List.cons_ne_nil _ _,all _ ok⟩

end JsProof.Test262.RestCapture
