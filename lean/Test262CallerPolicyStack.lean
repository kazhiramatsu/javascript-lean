import Test262CallerPolicyCalls

/-!
Strictness and the application frame projection for the legacy policy. Eval code inherits strictness in the direct case, but its evaluation context has no callable identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallerPolicy
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

/-- Positions below the queried leaf. Only application frames are kept.
The top-level evaluation context is not a callable. -/
inductive Site where
  | fn (head : Head) (constructed : Bool)
  | outer (head : Head)
  | accessor (write : Option Nat)
  | generated (constructed : Bool)
  | wrapper
  | named
  deriving Repr

structure Frame where
  site : Site
  strict : Bool
  deriving Repr

abbrev Stack := List Frame

def Via.frames (strictWrapper : Bool) : Via → Stack
  | .named => [⟨.named,strictWrapper⟩]
  | .function make =>
    -- Only the strict wrapper with 'return new Function(...)()' is tail-position.
    let f : Frame := ⟨.generated make,(SourceKind.function make).strict strictWrapper .returnF⟩
    if strictWrapper && !make then [f,⟨.wrapper,true⟩] else [f]
  | .eval | .dispatch .. => if strictWrapper then [⟨.wrapper,true⟩] else []

def ordinary (strict : Bool) : Frame := ⟨.fn .declaration false,strict⟩

def topCall (indirect : Bool) : SourceKind :=
  if indirect then .indirectEval else .directEval

def Form.frames : Form → Stack
  | .inactive _ | .evaluate _ => []
  | .active head c => [⟨.fn head c,localStrict false true⟩]
  | .dynamic c => [⟨.generated c,(SourceKind.function c).strict false .strictCall⟩]
  | .pair outer inner explicit =>
    let high := localStrict false (!explicit)
    [⟨.fn inner false,localStrict high explicit⟩,⟨.outer outer,high⟩]
  | .accessor _ write => [⟨.accessor write,localStrict false true⟩]
  | .through v => ordinary (localStrict false true) :: v.frames false
  | .alternate _ => [ordinary (localStrict false true)]
  | .wrapper v => ordinary (localStrict false false) :: v.frames true

def Form.callContext : Form → Bool
  | .evaluate indirect => (topCall indirect).strict false .strictCall
  | p => match p.frames with
    | [] => false
    | a::_ => a.strict

theorem eval_top (indirect : Bool) :
    (Form.evaluate indirect).callContext = true ∧
    (Form.evaluate indirect).frames = [] := by cases indirect <;> exact ⟨rfl,rfl⟩

theorem nested_strict (outer inner : Head) (explicit : Bool) :
    (Form.pair outer inner explicit).frames =
      [⟨.fn inner false,true⟩,⟨.outer outer,!explicit⟩] := by
  cases explicit <;> rfl

theorem caller_not_transitive (v : Via) :
    (Form.wrapper v).frames = ordinary false :: v.frames true ∧
    (Form.wrapper v).callContext = false := ⟨rfl,rfl⟩

inductive Kind where
  | sloppy | strict | method
  deriving Repr, DecidableEq

def Form.leaf : Form → Kind
  | .inactive _ => .strict
  | .alternate .getter => .method
  | .alternate .dynamic =>
      if (SourceKind.function false).strict false .helper then .strict else .sloppy
  | _ => .sloppy

def Form.name : Form → String
  | .inactive n => n
  | .alternate .getter => "get gNonStrict"
  | .alternate .bound => "gNonStrictBindee"
  | .alternate .dynamic => "anonymous"
  | _ => "gNonStrict"

def Form.guardOr : Form → Bool
  | .inactive _ => false
  | p => !p.legacy

theorem guarded_context (p : Form) (active : p.guardOr = true) :
    ∃ a rest, p.frames = a :: rest ∧ a.strict = true := by
  cases p with
  | pair outer inner explicit =>
    rw [nested_strict]
    exact ⟨_,_,rfl,rfl⟩
  | inactive | evaluate | wrapper => cases active
  | _ => exact ⟨_,_,rfl,rfl⟩

/-- The caller name is opaque except for the enclosing sloppy f that is
visible under the active extension. Projections use id 8 for the immediate
parent. The query itself always targets object 6. -/
def visible : Stack → Bool
  | [] => false
  | a::_ => !a.strict

theorem visible_iff (stack : Stack) : visible stack = true ↔
    ∃ a more, stack = a :: more ∧ a.strict = false := by
  constructor
  · intro hit
    cases stack with
    | nil => cases hit
    | cons a more =>
      refine ⟨a,more,rfl,?_⟩
      cases eq : a.strict with
      | false => rfl
      | true => rw [visible,eq] at hit; cases hit
  · rintro ⟨_,_,rfl,h⟩
    rw [visible,h]
    rfl

theorem guard_hidden {p : Form} (active : p.guardOr = true) : visible p.frames = false := by
  obtain ⟨a,rest,eq,strict⟩ := guarded_context p active
  rw [eq,visible,strict]
  rfl

end JsProof.Test262.CallerPolicy
