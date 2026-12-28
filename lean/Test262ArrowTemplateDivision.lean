import Test262ArrowTemplateGetter

/-!
Default parameters receive no actual arguments. Their numeric
expressions convert cooked UTF-16 text and divide left to right before
the arrow reads a or adds the two initialized bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowTemplate
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Objects.RegExpDisplay (Render Original)
open Objects.RegExpContext (Rule)
open RegExpPatternSource (Source literal compile)
open StringScripts (World)
open RegExpTemplate (Frame)
open Compound.ArithmeticNumber (quotient sum)

abbrev Scope := ArrowBindings.Scope

/-- The optional substitution is the primitive empty string. -/
structure Division where
  unit : Nat
  splice : Bool
  divisor : Nat
  more : List Nat
  deriving Lean.ToExpr, Repr

def Division.template (d : Division) : Text :=
  if d.splice then [d.unit] ++ (ascii "") ++ [] else [d.unit]

theorem empty_substitution (d : Division) : d.template = [d.unit] := by
  cases d with
  | mk u b v xs => cases b <;> rfl

def divide : Number → List Nat → Option Number
  | x,[] => some x
  | x,n::ns => do divide (← quotient x (.ofNat n)) ns

inductive Divides : Number → List Nat → Number → Prop where
  | done : Divides x [] x
  | next : quotient x (.ofNat n) = some q → Divides q tail out → Divides x (n::tail) out

theorem divide_iff {x ns out} : divide x ns = some out ↔ Divides x ns out := by
  induction ns generalizing x with
  | nil =>
    constructor
    · intro ok; cases ok; exact .done
    · intro ok; cases ok; rfl
  | cons n ns ih =>
    constructor
    · intro ok
      obtain ⟨q,step,ok⟩ := unpack ok
      exact .next step (ih.mp ok)
    · intro ok
      cases ok with
      | next step rest => exact repack step (ih.mpr rest)

def Division.eval (d : Division) : Option Number := do
  let x ← NumericText.toNumber d.template
  divide x (d.divisor::d.more)

theorem division_iff {d : Division} {v} :
    d.eval = some v ↔ ∃ x, NumericText.toNumber [d.unit] = some x ∧
      Divides x (d.divisor::d.more) v := by
  rw [Division.eval,empty_substitution]
  constructor
  · intro ok
    obtain ⟨x,convert,ran⟩ := unpack ok
    exact ⟨x,convert,divide_iff.mp ran⟩
  · rintro ⟨_,convert,ran⟩
    exact repack convert (divide_iff.mpr ran)

structure Arithmetic where
  a : Division
  b : Option Division
  expected : Nat
  deriving Lean.ToExpr, Repr

def expression : Option Division → ArrowBindings.Term
  | none => .atom (.name "a")
  | some _ => .binary false (.name "a") (.name "b")

def one (v : V) : Scope := ⟨[("a",v)],[]⟩
def two (a b : V) : Scope := ⟨[("b",b),("a",a)],[]⟩

def init (p : Arithmetic) : Option Scope := do
  let x := Objects.Value.primitive (.number (← p.a.eval))
  match p.b with
  | none => pure (one x)
  | some d => pure (two x (.primitive (.number (← d.eval))))

inductive Initialized (a : Division) : Option Division → Scope → Prop where
  | single : a.eval = some x → Initialized a none (one (.primitive (.number x)))
  | pair : a.eval = some x → b.eval = some y →
    Initialized a (some b) (two (.primitive (.number x)) (.primitive (.number y)))

theorem init_iff {p scope} : init p = some scope ↔ Initialized p.a p.b scope := by
  cases p with
  | mk a b e =>
    cases b with
    | none =>
      constructor
      · intro ok
        obtain ⟨_,ran,ok⟩ := unpack ok
        cases ok; exact .single ran
      · intro ok; cases ok with
        | single ran => exact repack ran rfl
    | some b =>
      constructor
      · intro ok
        obtain ⟨_,left,ok⟩ := unpack ok
        obtain ⟨_,right,ok⟩ := unpack ok
        cases ok; exact .pair left right
      · intro ok; cases ok with
        | pair left right => exact repack left (repack right rfl)

def arithmetic (p : Arithmetic) : Option V := do
  let scope ← init p
  let (v,_) ← (expression p.b).eval scope ArrowBindings.initial
  pure v

def Compared (p : Arithmetic) :=
  ∃ scope t, Initialized p.a p.b scope ∧ ArrowBindings.Evaluates scope ArrowBindings.initial
    (expression p.b) (num p.expected) t

def checked (p : Arithmetic) := decide (arithmetic p = some (num p.expected))

theorem checked_iff {p} : checked p = true ↔ Compared p := by
  constructor
  · intro ok
    obtain ⟨scope,initScope,ran⟩ := unpack (of_decide_eq_true ok)
    obtain ⟨⟨x,t⟩,body,out⟩ := unpack ran
    cases out
    exact ⟨scope,t,init_iff.mp initScope,ArrowBindings.eval_iff.mp body⟩
  · rintro ⟨_,_,ready,body⟩
    exact decide_eq_true (repack (init_iff.mpr ready)
      (repack (ArrowBindings.eval_iff.mpr body) rfl))

end JsProof.Test262.ArrowTemplate
