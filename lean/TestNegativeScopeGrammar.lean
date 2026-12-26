import TestNegativeClassRead

/-!
Necessary ECMAScript 2025 conditions for strict nested functions, class
heritage, lexical declarations, labels and line-sensitive constructs.
See §§11.2.2, 12.10, 13.3, 14.7, 14.12, 15.5, 15.7 and 16.1.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Scopes

local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

/-- Evaluation of heritage starts outside the class's own private
    environment. Each class in a top-level heritage chain introduces
    bindings for its own body, without exporting them to the next layer. -/
structure Layer where
  declared : List String
  reads : List String
  deriving Repr

def Layer.ofClass (body : List Classes.Component) : Layer :=
  ⟨Classes.privateNames body, body.flatMap fun e => e.notes.needs⟩

def Layer.Resolved (l : Layer) : Prop := ∀ w, w ∈ l.reads → w ∈ l.declared

def Layer.resolved (l : Layer) : Bool :=
  l.reads.all fun w => !Bindings.fresh w l.declared

private theorem checkAll {xs : List α} {p : α → Bool} :
    xs.all p = true ↔ ∀ x, x ∈ xs → p x = true := by
  induction xs with
  | nil => exact ⟨fun _ _ mem => (nomatch mem), fun _ => rfl⟩
  | cons x xs ih =>
    change (p x && xs.all p) = true ↔ _
    rw [Bool.and_eq_true]
    constructor
    · rintro ⟨head, tail⟩ y mem
      cases mem with
      | head => exact head
      | tail _ known => exact ih.mp tail y known
    · intro h
      exact ⟨h x (.head _), ih.mpr fun y mem => h y (.tail _ mem)⟩

/-- Boolean membership, with no choice principle. -/
private theorem member_iff {w : String} {names : List String} :
    (!Bindings.fresh w names) = true ↔ w ∈ names := by
  induction names with
  | nil => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | cons x xs ih =>
    by_cases eq : w = x
    · cases eq
      have same : (w == w) = true := decide_eq_true rfl
      unfold Bindings.fresh
      rw [same]
      exact ⟨fun _ => .head _, fun _ => rfl⟩
    · have diff : (w == x) = false := decide_eq_false eq
      unfold Bindings.fresh
      rw [diff]
      constructor
      · intro yes; exact .tail _ (ih.mp yes)
      · intro found
        cases found with
        | head => exact False.elim (eq rfl)
        | tail _ mem => exact ih.mpr mem

theorem layer_iff {l} : Layer.resolved l = true ↔ Layer.Resolved l := by
  constructor
  · intro h w mem
    exact member_iff.mp (checkAll.mp h w mem)
  · intro h
    exact checkAll.mpr fun w mem => member_iff.mpr (h w mem)

def Resolved (levels : List Layer) : Prop := ∀ l, l ∈ levels → l.Resolved

theorem resolved_iff {levels} : List.all levels Layer.resolved = true ↔ Resolved levels := by
  constructor
  · intro h l mem
    exact layer_iff.mp (checkAll.mp h l mem)
  · intro h
    exact checkAll.mpr fun l mem => layer_iff.mpr (h l mem)

/-- Extending an unresolved heritage chain with a derived class cannot
    retroactively make a private reference in a superclass valid. -/
theorem missing_before_derived {levels l w}
    (level : l ∈ levels) (read : w ∈ Layer.reads l) (absent : w ∉ l.declared)
    (derived : List Layer) : ¬ Resolved (levels ++ derived) := by
  intro h
  exact absent (h l (List.mem_append_left _ level) w read)

inductive Scope where
  | script | block | lexical | lexicalVar | labels
  deriving Repr

inductive YieldPosition where
  | assignment | delegated (lineBreak : Bool) | conditionalTest | additiveRight
  deriving Repr

/-- YieldExpression is an alternative of AssignmentExpression. A bare
    YieldExpression is not a ShortCircuitExpression or an additive operand.
    Delegation has a restricted token after yield. -/
inductive YieldProduction : YieldPosition → Prop where
  | assignment : YieldProduction .assignment
  | delegated : YieldProduction (.delegated false)

def yieldOk : YieldPosition → Bool
  | .assignment | .delegated false => true
  | _ => false

inductive Separator where
  | explicit | rightBrace | implicit (lineBreak : Bool) (continuesInitializer : Bool)
  deriving Repr

inductive FieldSeparator : Separator → Prop where
  | explicit : FieldSeparator .explicit
  | rightBrace : FieldSeparator .rightBrace
  | implicit : FieldSeparator (.implicit true false)

def separated : Separator → Bool
  | .explicit | .rightBrace | .implicit true false => true
  | _ => false

theorem separator_iff {s} : separated s = true ↔ FieldSeparator s := by
  constructor
  · intro yes
    cases s with
    | explicit => exact .explicit
    | rightBrace => exact .rightBrace
    | implicit gap continues =>
      cases gap <;> cases continues <;> first | constructor | cases yes
  · intro h; cases h <;> rfl

inductive Heritage where
  | leftHandSide | groupedArrow | bareArrow
  deriving Repr

inductive PropertySite where
  | bindingKey | superAccess
  deriving Repr

inductive BlockKind where
  | plain | staticBlock | function
  deriving Repr

inductive Statement where
  | ordinary | returning | awaiting | withObject
  deriving Repr

inductive AllowedStatement : BlockKind → Bool → Statement → Prop where
  | ordinary : AllowedStatement k strict .ordinary
  | returning : AllowedStatement .function strict .returning
  | awaiting : AllowedStatement .function strict .awaiting
  | withObject : AllowedStatement k false .withObject

def statementOk : BlockKind → Bool → Statement → Bool
  | _, _, .ordinary | .function, _, .returning | .function, _, .awaiting
  | _, false, .withObject => true
  | _, _, _ => false

inductive Claim where
  | identifier (req : Names.Requirement)
  | distinct (place : Scope) (first second : String)
  | jump (name : String) (targets : List String)
  | privateScope (levels : List Layer)
  | property (site : PropertySite) (key : Classes.Key)
  | heritage (kind : Heritage)
  | staticName (word : String)
  | computed (use : Classes.Occurrence)
  | statement (kind : BlockKind) (strict : Bool) (s : Statement)
  | yieldUse (position : YieldPosition)
  | field (boundary : Separator)
  | arrowEquality (parenthesized : Bool)
  deriving Repr

/-- Each claim states one independently necessary grammar requirement.
    The Script's prefix cannot remove a class's implicit strict mode. -/
inductive Permitted (_strict : Bool) : Claim → Prop where
  | identifier : Names.Permitted true req → Permitted _strict (.identifier req)
  | distinct : x ≠ y → Permitted _strict (.distinct place x y)
  | jump : x ∈ ys → Permitted _strict (.jump x ys)
  | privateScope : Resolved ls → Permitted _strict (.privateScope ls)
  | publicKey : Permitted _strict (.property site (.publicName x))
  | computedKey : Permitted _strict (.property site .computed)
  | heritage : Permitted _strict (.heritage .leftHandSide)
  | grouped : Permitted _strict (.heritage .groupedArrow)
  | staticName : w ≠ "await" → Permitted _strict (.staticName w)
  | computed : Classes.FieldSafe use → Permitted _strict (.computed use)
  | statement : AllowedStatement k s x → Permitted _strict (.statement k s x)
  | yieldUse : YieldProduction p → Permitted _strict (.yieldUse p)
  | field : FieldSeparator s → Permitted _strict (.field s)
  | arrowEquality : Permitted _strict (.arrowEquality true)

def permitted (_strict : Bool) : Claim → Bool
  | .identifier req => (Names.violation true req).isNone
  | .distinct _ x y => !(x == y)
  | .jump name targets => !Bindings.fresh name targets
  | .privateScope levels => levels.all Layer.resolved
  | .property _ (.privateName _) | .heritage .bareArrow => false
  | .property _ _ | .heritage _ => true
  | .staticName w => !(w == "await")
  | .computed use => Classes.fieldSafe use
  | .statement k s x => statementOk k s x
  | .yieldUse p => yieldOk p
  | .field s => separated s
  | .arrowEquality grouped => grouped

theorem Permitted.checked {strict claim} (h : Permitted strict claim) :
    permitted strict claim = true := by
  cases h with
  | identifier ok => dsimp only [permitted]; rw [ok.accepted]; rfl
  | @distinct x y _ neq =>
    have diff : (x == y) = false := decide_eq_false neq
    dsimp only [permitted]; rw [diff]; rfl
  | jump found => exact member_iff.mpr found
  | privateScope ok => exact resolved_iff.mpr ok
  | @staticName w ok =>
    have diff : (w == "await") = false := decide_eq_false ok
    dsimp only [permitted]; rw [diff]; rfl
  | computed ok => exact Classes.fieldSafe_iff.mpr ok
  | statement ok => cases ok <;> rfl
  | yieldUse ok => cases ok <;> rfl
  | field ok => exact separator_iff.mpr ok
  | _ => rfl

theorem Permitted.sloppy {claim} (h : Permitted true claim) : Permitted false claim := by
  cases h <;> constructor <;> assumption

abbrev Reason := Claim
def reason (c : Claim) := c

end JsProof.Test262.Negative.Scopes
