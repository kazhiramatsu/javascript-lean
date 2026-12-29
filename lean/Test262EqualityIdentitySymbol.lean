import Test262EqualityIdentityOperator

/-!
ECMA-262 16th edition §§6.1.5, 20.4.1.1, 20.4.3.4. The allocation journal extends arbitrary earlier symbols. Auto-boxing for a valueOf read retains the primitive receiver. The returned identity is exactly the input, so the proof permits direct computation without retaining an inaccessible temporary wrapper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EqualityIdentity
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open Objects (ObjectId Object SymbolId)
open AnnexProperty (allowed permit)

open Symbols (Pool Journal Earlier replay next)

structure SymbolsPair where
  a : SymbolId
  b : SymbolId
  pool : Pool

def issue (prior : Pool) (hist : Journal) (left right : Text) : SymbolsPair :=
  let one := Symbols.Event.create (some left)::hist
  let two := Symbols.Event.create (some right)::one
  ⟨next (replay prior hist),next (replay prior one),replay prior two⟩

theorem symbol_order (valid : Earlier prior) (hist : Journal) (a b : Text) :
    let p := issue prior hist a b
    p.a ≠ p.b ∧
      Symbols.atId p.a p.pool = some (.localId hist.length (some a)) ∧
      Symbols.atId p.b p.pool = some (.localId (hist.length+1) (some b)) := by
  let one := Symbols.Event.create (some a)::hist
  have first := (Symbols.creates_fresh valid hist (some a)).1
  have second := Symbols.creates_fresh valid one (some b)
  have old := Symbols.stable (.localId one.length (some b)) first
  exact ⟨second.2 _ _ first,Symbols.reread old,Symbols.reread second.1⟩

theorem repeated_description (valid : Earlier prior) (hist : Journal) (a : Text)
    (op : Operator) : let p := issue prior hist a a
    Evaluates op (.symbol p.a) (.symbol p.b) op.negative :=
  symbol_iff.mpr (distinct op (symbol_order valid hist a a).1)

inductive Local where
  | a
  | b
  deriving Lean.ToExpr

def Local.id (pair : SymbolsPair) : Local → SymbolId
  | .a => pair.a
  | .b => pair.b

structure Reference where
  name : Local
  unwrap : Bool
  deriving Lean.ToExpr

def reference (pair : SymbolsPair) (ref : Reference) : SymbolId := Local.id pair ref.name

open SymbolPrototype (withBox Member)
def Invoked (p : Pool) (i j : SymbolId) :=
  Objects.Boxing.Executes SymbolPrototype.realm SymbolPrototype.initial .call (.symbol i)
    ⟨.normal SymbolPrototype.wrapperId,withBox i,[.box (.symbol i) (.normal SymbolPrototype.wrapperId)]⟩ ∧
  Objects.Get (SymbolPrototype.getterCall p) (withBox i) SymbolPrototype.wrapperId
    Member.valueOf.key (.symbol i) 2 (.normal (.object Member.valueOf.id),withBox i) ∧
  SymbolPrototype.call p (withBox i) .valueOf (.symbol i) [] = .normal (.symbol j)

theorem valueOf_iff : Invoked pool i j ↔ i = j := by
  constructor
  · rintro ⟨_,_,hit⟩
    cases hit; rfl
  · rintro rfl
    exact ⟨SymbolPrototype.symbol_box i,
      SymbolPrototype.method_read i .valueOf (by intro bad; cases bad) _ _,
      SymbolPrototype.call_ok .direct .valueOf pool []⟩

def Obtained (p : SymbolsPair) (r : Reference) (i : SymbolId) :=
  if r.unwrap then Invoked p.pool (Local.id p r.name) i else Local.id p r.name = i

theorem reference_iff : reference p r = i ↔ Obtained p r i := by
  rw [Obtained]
  split
  · exact valueOf_iff.symm
  · exact Iff.rfl

structure Assertion where
  left : Reference
  op : Operator
  right : Reference
  expected : Bool
  deriving Lean.ToExpr

def equalSymbols (p : SymbolsPair) (q : Assertion) : Bool :=
  decide (q.op.answer (reference p q.left) (reference p q.right) = q.expected)

def SymbolCheck (p : SymbolsPair) (q : Assertion) :=
  ∃ i j, Obtained p q.left i ∧ Obtained p q.right j ∧
    Evaluates q.op (.symbol i) (.symbol j) q.expected

theorem equalSymbols_iff : equalSymbols p q = true ↔ SymbolCheck p q := by
  rw [equalSymbols,decide_eq_true_eq]
  constructor
  · intro ok
    exact ⟨_,_,reference_iff.mp rfl,reference_iff.mp rfl,symbol_iff.mpr ok⟩
  · rintro ⟨_,_,a,b,observed⟩
    rw [reference_iff.mpr a,reference_iff.mpr b]
    exact symbol_iff.mp observed

inductive AllSymbols (p : SymbolsPair) : List Assertion → Prop where
  | nil : AllSymbols p []
  | cons : SymbolCheck p q → AllSymbols p qs → AllSymbols p (q::qs)

theorem symbols_iff : qs.all (equalSymbols p) = true ↔ AllSymbols p qs := by
  induction qs with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true,equalSymbols_iff,ih]
    constructor
    · rintro ⟨first,tail⟩; exact .cons first tail
    · intro ok; cases ok with | cons first tail => exact ⟨first,tail⟩

theorem independent (a : p.a ≠ p.b) (b : t.a ≠ t.b) (q : Assertion) :
    equalSymbols p q = equalSymbols t q := by
  obtain ⟨⟨left,l⟩,op,⟨right,r⟩,expected⟩ := q
  apply congrArg (fun v => decide (v = expected))
  cases left <;> cases right <;> dsimp only [reference,Local.id]
  · rw [alias,alias]
  · rw [distinct op a,distinct op b]
  · rw [distinct op (Ne.symm a),distinct op (Ne.symm b)]
  · rw [alias,alias]

theorem arbitrary_history (ok : AllSymbols (issue [] [] x y) qs)
    (valid : Earlier prior) (hist : Journal) : AllSymbols (issue prior hist x y) qs := by
  apply symbols_iff.mp
  have proof := symbols_iff.mpr ok
  clear ok
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at proof ⊢
    rw [independent (symbol_order valid hist x y).1
      (symbol_order Symbols.empty_earlier [] x y).1]
    exact ⟨proof.1,ih proof.2⟩

end JsProof.Test262.EqualityIdentity
