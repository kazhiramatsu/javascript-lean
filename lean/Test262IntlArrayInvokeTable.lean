import Test262IntlArrayInvokeRead
import Test262ArrayLocaleElementsArgsTable

/-!
The actual arguments and expected arguments occupy two distinct dense arrays in every row. Retain the shared sentinel object in slot 2. The table and each spread are governed by the ordinary indexed iterator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlArrayInvoke
open Values Objects


open GeneratorMeta (V key)
open ArrayLocaleElements.Args (Arg parameters sentinel Collected visible)
open Iteration
open ArrayJoin.Dense (array)
abbrev Store := Heap Unit

def Row.actual (r : Row) := r.args.map Arg.value
def Row.forwarded (r : Row) := parameters true r.actual
def Row.claim (r : Row) := r.expected.map Arg.value

def references (k : Nat) : List Row → List V
  | [] => []
  | _::xs => .object k :: references (k+3) xs

def record (k : Nat) (r : Row) : Object :=
  {properties:=[(key "label",.fresh (.primitive (.text r.label))),
    (key "args",.fresh (.object (k+1))),(key "expectedArgs",.fresh (.object (k+2)))]}

def storage (k : Nat) : List Row → List Object
  | [] => []
  | r::rs => record k r :: array id r.actual :: array id r.claim :: storage (k+3) rs
def base (rs : List Row) := [{},{},sentinel,{},array id (references 5 rs)]
def table (rs : List Row) : Store := ⟨base rs ++ storage 5 rs,()⟩

def agrees (r : Row) := match r.claim with
  | [x,y] => decide (x = r.actual.headD .undef ∧ y = r.actual.tail.headD .undef)
  | _ => false

theorem aligned {r : Row} (ok : agrees r = true) : r.claim = r.forwarded := by
  rw [agrees] at ok
  cases data : r.claim with
  | nil => rw [data] at ok; cases ok
  | cons x xs =>
    cases xs with
    | nil => rw [data] at ok;cases ok
    | cons y ys =>
      cases ys with
      | nil =>
        rw [data] at ok
        have eq := of_decide_eq_true ok
        rw [eq.1,eq.2]
        rfl
      | cons => rw [data] at ok;cases ok

structure Entry (h : Store) (k : Nat) (r : Row) : Prop where
  supplied : h.node k = some (record k r)
  label : (record k r).own (key "label") = some (.fresh (.primitive (.text r.label)))
  args : (record k r).own (key "args") = some (.fresh (.object (k+1)))
  reference : (record k r).own (key "expectedArgs") = some (.fresh (.object (k+2)))
  spread : Collected h (k+1) r.actual
  expected : Collected h (k+2) r.claim
  same : r.claim = r.forwarded

inductive Entries (h : Store) : Nat → List Row → Prop where
  | nil : Entries h k []
  | cons : Entry h k r → Entries h (k+3) rs → Entries h k (r::rs)

def bounded : List Row → Bool
  | [] => true
  | x::xs => decide (x.actual.length ≤ Arrays.maxLength) && agrees x && bounded xs

theorem installed {rs : List Row} (ok : bounded rs = true) (pre : List Object) {k : Nat}
    (eq : k = pre.length) : Entries ⟨pre ++ storage k rs,()⟩ k rs := by
  induction rs generalizing pre k with
  | nil => exact .nil
  | cons r rs ih =>
    rw [bounded,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    subst k
    let first := record pre.length r
    let second := array id r.actual
    let third := array id r.claim
    let rest := storage (pre.length+3) rs
    have arg := visible (pre ++ [first]) second (third::rest)
    have claimed := visible (pre ++ [first,second]) third rest
    rw [List.length_append,List.append_assoc] at arg claimed
    have expected := aligned ok.1.2
    have fit : r.claim.length ≤ Arrays.maxLength := by
      rw [expected]
      exact show 2 ≤ Arrays.maxLength by decide
    refine .cons ⟨visible pre first _,rfl,rfl,rfl,Indexed.Literal.dense _ arg ok.1.1,
      Indexed.Literal.dense _ claimed fit,expected⟩ ?_
    have tail := ih ok.2 (pre ++ [first,second,third]) (k:=pre.length+3)
      (by rw [List.length_append];rfl)
    rw [List.append_assoc] at tail
    exact tail

theorem references_length (k : Nat) (rs : List Row) : (references k rs).length = rs.length := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih => exact congrArg Nat.succ (ih _)
end JsProof.Test262.IntlArrayInvoke
