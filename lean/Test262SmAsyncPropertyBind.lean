import Test262SmAsyncPropertyObject

/-!
Resolve each binding through the actual source property name. An initializer is used exactly when Get returns undefined. Every successful lookup and default path preserves the heap. A failed or duplicate lexical binding cannot turn into a successful assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAsyncProperty
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open GeneratorMeta (World fn unpack repack)
open FunctionNew (deny)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

structure Binding where
  source : Name
  target : Name
  fallback : Option Nat
  deriving Repr, Lean.ToExpr

def Binding.select (b : Binding) : V → V
  | .primitive .undef => (b.fallback.map num).getD .undef
  | v => v

theorem uses_default (x y : Name) (n : Nat) :
    Binding.select ⟨x,y,some n⟩ .undef = num n := rfl

theorem defined (b : Binding) (v : V) (someValue : v ≠ .undef) :
    b.select v = v := by
  cases v with
  | symbol | object => rfl
  | primitive d => cases d <;> first | rfl | exact False.elim (someValue rfl)

def unpackFields (i : ObjectId) : List Binding → World → Option World
  | [],h => some h
  | b::bs,h => do
    let v ← read h i (key b.source.id)
    let t ← h.bind b.target.id (b.select v)
    unpackFields i bs t

inductive Bound (i : ObjectId) : List Binding → World → World → Prop
  | done : Bound i [] h h
  | step {b : Binding} (value : Reads h i (key b.source.id) v)
      (assign : h.bind b.target.id (b.select v) = some m)
      (tail : Bound i bs m t) : Bound i (b::bs) h t

theorem unpack_iff : unpackFields i bs h = some t ↔ Bound i bs h t := by
  constructor
  · induction bs generalizing h with
    | nil => intro ok;cases ok;exact .done
    | cons b bs ih =>
      intro ok
      rw [unpackFields] at ok
      obtain ⟨v,value,ok⟩ := unpack ok
      obtain ⟨m,bind,tail⟩ := unpack ok
      exact .step (read_iff.mp value) bind (ih tail)
  · intro ok
    induction ok with
    | done => rfl
    | step value assign _ ih =>
      rw [unpackFields]
      exact repack (read_iff.mpr value) (repack assign ih)

theorem bound_value {h t : World} (ok : h.bind name v = some t) :
    h.read name = none ∧ t.read name = some v ∧ t.heap = h.heap := by
  unfold GeneratorMeta.World.bind at ok
  cases prior : h.read name with
  | some old => rw [prior] at ok;cases ok
  | none =>
    rw [prior] at ok;cases ok
    exact ⟨rfl,by simp only [GeneratorMeta.World.read,GeneratorMeta.resolve,↓reduceIte],rfl⟩

theorem Bound.same_heap (ok : Bound i bs h t) : t.heap = h.heap := by
  induction ok with
  | done => rfl
  | step _ assign _ ih => exact ih.trans (bound_value assign).2.2

inductive Term where
  | variableRef (x : Name)
  | field (base field : Name)
  | function (base field : Name)
  | nameOf (base field : Name)
  deriving Repr, Lean.ToExpr

def getField (h : World) (x f : Name) : Option V := do
  let .object i ← h.read x.id | none
  read h i (key f.id)

def Term.eval (h : World) : Term → Option V
  | .variableRef x => h.read x.id
  | .field x f => getField h x f
  | .function x f => do pure (flag (← h.instanceTest (←getField h x f) 3))
  | .nameOf x f => do
    let .object i ← getField h x f | none
    read h i (key "name")

def Access (h : World) (x f : Name) (v : V) :=
  ∃ i, h.read x.id = some (.object i) ∧ Reads h i (key f.id) v

theorem access_iff : getField h x f = some v ↔ Access h x f v := by
  constructor
  · intro ok
    obtain ⟨ref,found,ok⟩ := unpack ok
    cases ref with
    | object i => exact ⟨i,found,read_iff.mp ok⟩
    | _ => cases ok
  · rintro ⟨_,found,ok⟩
    exact repack found (read_iff.mpr ok)

inductive ValueOf (h : World) : Term → V → Prop
  | binding {x : Name} (look : h.read x.id = some v) : ValueOf h (.variableRef x) v
  | field (look : Access h x f v) : ValueOf h (.field x f) v
  | function (look : Access h x f v) (test : h.instanceTest v 3 = some b) :
      ValueOf h (.function x f) (flag b)
  | name (look : Access h x f (.object i)) (found : Reads h i (key "name") v) :
      ValueOf h (.nameOf x f) v

theorem eval_iff : Term.eval h e = some v ↔ ValueOf h e v := by
  constructor
  · cases e with
    | variableRef => exact ValueOf.binding
    | field => exact fun ok => .field (access_iff.mp ok)
    | function x f =>
      intro ok
      rw [Term.eval] at ok
      obtain ⟨a,look,ok⟩ := unpack ok
      obtain ⟨b,test,ok⟩ := unpack ok
      cases ok
      exact .function (access_iff.mp look) test
    | nameOf x f =>
      intro ok
      rw [Term.eval] at ok
      obtain ⟨a,look,ok⟩ := unpack ok
      cases a with
      | object i => exact .name (access_iff.mp look) (read_iff.mp ok)
      | _ => cases ok
  · intro ok
    cases ok with
    | binding look => exact look
    | field look => exact access_iff.mpr look
    | function look test =>
      rw [Term.eval]
      exact repack (access_iff.mpr look) (repack test rfl)
    | name look found =>
      rw [Term.eval]
      exact repack (access_iff.mpr look) (read_iff.mpr found)

end JsProof.Test262.SmAsyncProperty
