import Test262AsyncSourceTextLex

/-!
ECMA-262 (2025) §§7.1.1, 15.4, 15.7, 20.2.1.1.1 and 20.2.3.5. The branch on available [[SourceText]] has an exact code-unit result. String compilation, when used, is enabled by the host.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSourceText
open Values

def units (s : String) : Text := (bytes s).map Char.toNat

inductive Flavor where
  | ordinary | generator | asynchronous | asyncGenerator
  deriving Lean.ToExpr, DecidableEq

def Flavor.intro : Flavor → Text
  | .ordinary => units "function"
  | .generator => units "function*"
  | .asynchronous => units "async function"
  | .asyncGenerator => units "async function*"

structure Dynamic where
  fn : Flavor
  first : Text
  second : Text
  body : Text
  deriving Lean.ToExpr

def Dynamic.parameters (d : Dynamic) : Text := d.first ++ [44] ++ d.second

def Dynamic.block (d : Dynamic) : Text := [10] ++ d.body ++ [10]

def Dynamic.source (d : Dynamic) : Text :=
  d.fn.intro ++ units " anonymous(" ++ d.parameters ++ [10] ++ units ") {" ++ d.block ++ [125]

/-- Each parse runs separately, before the two fragments are joined.
Both sentinels added by CreateDynamicFunction are line feeds. -/
def compile (source : Text) : Option (List Runtime.Lexeme) := do
  guard (source.all (fun n => n < 128))
  let ts ← Runtime.Lex.scan false (source.length+1) false (source.map Char.ofNat)
  return ts.map Runtime.Token.lexeme

def Dynamic.valid (d : Dynamic) : Bool :=
  let parameters := compile d.parameters
  let body := compile d.block
  decide (parameters = some [.word "a",.comma,.word "b",.comma,.word "c"]) &&
    (decide (body = some [.semi]) ||
      (decide (d.fn = .generator) && decide (body = some [.word "yield",.word "yield",.semi])))

inductive Place where
  | object | classObject | prototype | privateClass | privateInstance
  deriving Lean.ToExpr, DecidableEq

inductive Slot where
  | value | getter | setter
  deriving Lean.ToExpr, DecidableEq

structure Address where
  home : Place
  key : Text
  slot : Slot
  deriving Lean.ToExpr, DecidableEq

/-- The source comes from the definition. The separate address used
to obtain a public method or descriptor field must match its own slot.
Private reads here are within the same class and use the exact brand
installed there. No fall-through to the prototype is supported. -/
inductive Definition where
  | literal (source : Text)
  | method (own request : Address) (source : Text)
  | dynamic (creation : Dynamic)
  deriving Lean.ToExpr

def Definition.source : Definition → Text
  | .literal s | .method _ _ s => s
  | .dynamic d => d.source

def Definition.available : Definition → Bool
  | .literal _ => true
  | .method own request _ => decide (own = request)
  | .dynamic d => d.valid

/-- Pristine Object.prototype.valueOf returns the original object.
The next step in ToPrimitive for the empty-string addition is
Function.prototype.toString, under HostHasSourceTextAvailable = true. -/
def stringify (d : Definition) : Option Text :=
  if d.available then some d.source else none

theorem stringify_iff {d : Definition} {s : Text} :
    stringify d = some s ↔ d.available = true ∧ d.source = s := by
  unfold stringify
  cases d.available <;> simp

theorem method_iff {own request source s} :
    stringify (.method own request source) = some s ↔ own = request ∧ source = s := by
  rw [stringify_iff]
  exact and_congr (decide_eq_true_iff) Iff.rfl

theorem dynamic_iff {d : Dynamic} {s : Text} :
    stringify (.dynamic d) = some s ↔
      compile d.parameters = some [.word "a",.comma,.word "b",.comma,.word "c"] ∧
      (compile d.block = some [.semi] ∨
       d.fn = .generator ∧ compile d.block = some [.word "yield",.word "yield",.semi]) ∧
      d.source = s := by
  simp only [stringify_iff,Definition.available,Definition.source,Dynamic.valid,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_iff,and_assoc]

structure Binding where
  name : String
  value : Definition
  deriving Lean.ToExpr

structure Assertion where
  name : String
  expected : Text
  deriving Lean.ToExpr

structure Program where
  definitions : List Binding
  checks : List Assertion
  deriving Lean.ToExpr

/-- The profile reads the observations in declaration order. No helper
fallback to implementation-defined native source is used in a proof. -/
def verify : List Binding → List Assertion → Bool
  | [], [] => true
  | b :: bs, a :: rest =>
    decide (b.name = a.name) && decide (stringify b.value = some a.expected) &&
      verify bs rest
  | _, _ => false

inductive Observed : List Binding → List Assertion → Prop where
  | done : Observed [] []
  | next {b : Binding} {a : Assertion} :
      b.name = a.name → stringify b.value = some a.expected →
      Observed bs rest → Observed (b :: bs) (a :: rest)

theorem verify_iff {bs as} : verify bs as = true ↔ Observed bs as := by
  constructor
  · induction bs generalizing as with
    | nil =>
      cases as with
      | nil => exact fun _ => .done
      | cons => intro h; cases h
    | cons b bs ih =>
      intro h
      cases as with
      | nil => cases h
      | cons a rest =>
        rw [verify,Bool.and_eq_true,Bool.and_eq_true] at h
        exact .next (of_decide_eq_true h.1.1) (of_decide_eq_true h.1.2) (ih h.2)
  · intro h
    induction h with
    | done => rfl
    | next hn hs _ ih =>
      rw [verify,Bool.and_eq_true,Bool.and_eq_true]
      exact ⟨⟨decide_eq_true hn,decide_eq_true hs⟩,ih⟩

theorem Observed.counts {bs as} (h : Observed bs as) : bs.length = as.length := by
  induction h with
  | done => rfl
  | next _ _ _ ih => exact congrArg Nat.succ ih

theorem Observed.each {bs as} (h : Observed bs as) {a : Assertion} (seen : a ∈ as) :
    ∃ b ∈ bs, b.name = a.name ∧ b.value.available = true ∧
      b.value.source.length = a.expected.length ∧
      ∀ i, Text.unitAt b.value.source i = Text.unitAt a.expected i := by
  induction h with
  | done => cases seen
  | @next bs rest b a' hn hs _ ih =>
    cases List.mem_cons.mp seen with
    | inl eq =>
      subst a
      obtain ⟨ready,e⟩ := stringify_iff.mp hs
      exact ⟨b,.head _,hn,ready,Text.equal_units.mp (Text.equal_iff.mpr e)⟩
    | inr later =>
      obtain ⟨v,mem,p⟩ := ih later
      exact ⟨v,.tail _ mem,p⟩

def check (p : Program) : Bool :=
  !p.definitions.isEmpty && verify p.definitions p.checks

def Success (p : Program) : Prop :=
  p.definitions.isEmpty = false ∧ Observed p.definitions p.checks

theorem check_iff {p : Program} : check p = true ↔ Success p := by
  simp [check,Success,verify_iff]

end JsProof.Test262.AsyncSourceText
