import TestNegativeModuleLex

/-!
Necessary early-error conditions for block and switch statement lists,
and for single statements (ECMA-262, 2025, §§14.2, 14.6–7, 14.11–13).
The local language retains the Annex B exceptions for ordinary functions
in non-strict conditional or labelled position. The duplicate check also
allows two ordinary functions in sloppy blocks as a conservative relaxation.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.BlockErrors

inductive Kind where
  | varDecl | lexical | ordinary | otherFunction | classDecl | resource
  deriving Repr

structure Binding where
  kind : Kind
  name : String
  deriving Repr

/-- VarDeclaredNames crosses nested statement blocks. Lexical names do not.
    A function body is a new boundary and never enters this list. -/
def exposed : List Binding → List Binding
  | [] => []
  | x :: rest => match x.kind with
    | .varDecl => x :: exposed rest
    | _ => exposed rest

theorem exposed_iff {b : Binding} {xs : List Binding} :
    b ∈ exposed xs ↔ b ∈ xs ∧ b.kind = .varDecl := by
  induction xs with
  | nil => exact ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
  | cons x xs ih =>
    unfold exposed
    cases role : x.kind with
    | varDecl =>
      constructor
      · intro mem
        cases mem with
        | head => exact ⟨.head _, role⟩
        | tail _ rest => exact ⟨.tail _ (ih.mp rest).1, (ih.mp rest).2⟩
      · rintro ⟨mem, isVar⟩
        cases mem with
        | head => exact .head _
        | tail _ rest => exact .tail _ (ih.mpr ⟨rest, isVar⟩)
    | _ =>
      constructor
      · intro mem; exact ⟨.tail _ (ih.mp mem).1, (ih.mp mem).2⟩
      · rintro ⟨mem, isVar⟩
        cases mem with
        | head => rw [role] at isVar; cases isVar
        | tail _ rest => exact ih.mpr ⟨rest, isVar⟩

def Compatible (strict : Bool) (a b : Binding) : Prop :=
  a.name = b.name →
    (a.kind = .varDecl ∧ b.kind = .varDecl) ∨
    (strict = false ∧ a.kind = .ordinary ∧ b.kind = .ordinary)

def compatible (strict : Bool) (a b : Binding) : Bool :=
  if a.name = b.name then
    match a.kind, b.kind with
    | .varDecl, .varDecl => true
    | .ordinary, .ordinary => !strict
    | _, _ => false
  else true

theorem compatible_iff {strict a b} : compatible strict a b = true ↔ Compatible strict a b := by
  unfold compatible Compatible
  by_cases same : a.name = b.name
  · rw [ite_eq_left same]
    constructor
    · obtain ⟨ka, na⟩ := a
      obtain ⟨kb, nb⟩ := b
      intro h _
      cases ka <;> cases kb <;> cases strict <;>
        first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl, rfl⟩ | cases h
    · intro ok
      rcases ok same with ⟨x, y⟩ | ⟨s, x, y⟩
      · rw [x, y]
      · rw [x, y, s]; rfl
  · rw [ite_eq_right same]
    exact ⟨fun _ eq => False.elim (same eq), fun _ => rfl⟩

inductive WellScoped (strict : Bool) : List Binding → Prop where
  | empty : WellScoped strict []
  | cons : (∀ b, b ∈ xs → Compatible strict x b) →
      WellScoped strict xs → WellScoped strict (x :: xs)

def wellScoped (strict : Bool) : List Binding → Bool
  | [] => true
  | x :: xs => xs.all (compatible strict x) && wellScoped strict xs

theorem scope_iff {strict xs} : wellScoped strict xs = true ↔ WellScoped strict xs := by
  induction xs with
  | nil => exact ⟨fun _ => .empty, fun _ => rfl⟩
  | cons x xs ih =>
    rw [wellScoped, Bool.and_eq_true, ModuleErrors.all_iff, ih]
    constructor
    · rintro ⟨head, rest⟩
      exact .cons (fun y mem => compatible_iff.mp (head y mem)) rest
    · intro ok
      cases ok with
      | cons head rest => exact ⟨fun y mem => compatible_iff.mpr (head y mem), rest⟩

theorem WellScoped.sloppy {xs} (ok : WellScoped true xs) : WellScoped false xs := by
  induction ok with
  | empty => exact .empty
  | cons head _ ih =>
    refine .cons (fun y mem same => ?_) ih
    rcases head y mem same with variables | ⟨bad, _⟩
    · exact Or.inl variables
    · cases bad

/-- A conflict may straddle arbitrarily many declarations and case clauses. -/
theorem WellScoped.pair {strict xs a ys b zs}
    (ok : WellScoped strict (xs ++ (a :: (ys ++ (b :: zs))))) :
    Compatible strict a b := by
  induction xs with
  | nil =>
    cases ok with
    | cons head _ => exact head b (List.mem_append_right _ (.head _))
  | cons x xs ih =>
    cases ok with
    | cons _ rest => exact ih rest

theorem strict_unique {xs a ys b zs}
    (ok : WellScoped true (xs ++ (a :: (ys ++ (b :: zs)))))
    (lexical : a.kind ≠ .varDecl) : a.name ≠ b.name := by
  intro same
  rcases ok.pair same with ⟨bad, _⟩ | ⟨bad, _⟩
  · exact lexical bad
  · cases bad

theorem disjoint {strict xs a ys b zs}
    (ok : WellScoped strict (xs ++ (a :: (ys ++ (b :: zs)))))
    (lexical : a.kind ≠ .varDecl) (variableKind : b.kind = .varDecl) :
    a.name ≠ b.name := by
  intro same
  rcases ok.pair same with ⟨bad, _⟩ | ⟨_, _, bad⟩
  · exact lexical bad
  · rw [variableKind] at bad; cases bad

inductive Context where
  | block | switchBody
  deriving Repr

inductive Slot where
  | conditional | loop | withBody | label | nestedLabel
  deriving Repr

/-- The only declaration admitted as a statement is an ordinary function,
    in a directly labelled item or an unlabelled conditional branch. -/
inductive Admitted : Bool → Slot → Kind → Prop where
  | varDecl : Admitted strict slot .varDecl
  | branch : Admitted false .conditional .ordinary
  | label : Admitted false .label .ordinary

def admitted : Bool → Slot → Kind → Bool
  | _, _, .varDecl => true
  | false, .conditional, .ordinary | false, .label, .ordinary => true
  | _, _, _ => false

theorem admitted_iff {strict slot kind} : admitted strict slot kind = true ↔
    Admitted strict slot kind := by
  constructor
  · intro h
    cases strict <;> cases slot <;> cases kind <;>
      first | exact .varDecl | exact .branch | exact .label | cases h
  · intro ok; cases ok <;> rfl

inductive Claim where
  | names (context : Context) (bindings : List Binding)
  | placed (slot : Slot) (kind : Kind)
  deriving Repr

inductive Reason where
  | redeclaration (context : Context)
  | placement (slot : Slot) (kind : Kind)
  deriving Repr

def reason : Claim → Reason
  | .names ctx _ => .redeclaration ctx
  | .placed slot kind => .placement slot kind

inductive Permitted (strict : Bool) : Claim → Prop where
  | names : WellScoped strict xs → Permitted strict (.names ctx xs)
  | placed : Admitted strict slot kind → Permitted strict (.placed slot kind)

def permitted (strict : Bool) : Claim → Bool
  | .names _ names => wellScoped strict names
  | .placed slot kind => admitted strict slot kind

theorem permitted_iff {strict claim} :
    permitted strict claim = true ↔ Permitted strict claim := by
  constructor
  · intro ok
    cases claim with
    | names _ _ => exact .names (scope_iff.mp ok)
    | placed _ _ => exact .placed (admitted_iff.mp ok)
  · intro ok
    cases ok with
    | names valid => exact scope_iff.mpr valid
    | placed valid => exact admitted_iff.mpr valid

theorem Permitted.checked {strict claim} (ok : Permitted strict claim) :
    permitted strict claim = true := permitted_iff.mpr ok

theorem Permitted.sloppy {claim} (ok : Permitted true claim) : Permitted false claim := by
  cases ok with
  | names valid => exact .names valid.sloppy
  | placed valid =>
    cases valid with
    | varDecl => exact .placed .varDecl

end JsProof.Test262.Negative.BlockErrors
