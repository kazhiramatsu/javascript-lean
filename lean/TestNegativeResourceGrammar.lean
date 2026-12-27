import TestNegativeScopeRead

/-!
Resource declaration side conditions in the current ECMA-262 grammar
§§8.2.3, 8.6.6, 14.3.1, 14.12 and 16.1. A direct Script or clause item is
distinct from a resource in a nested block. Each binding, including each
item after a comma, must be an initialized identifier.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.ResourceErrors

inductive Site where
  | script | functionBody | block | caseClause | defaultClause
  deriving Repr

inductive AllowedSite : Site → Prop where
  | body : AllowedSite .functionBody
  | block : AllowedSite .block

def siteAllowed : Site → Bool
  | .block | .functionBody => true
  | _ => false

theorem site_iff {s} : siteAllowed s = true ↔ AllowedSite s := by
  constructor
  · intro h
    cases s <;> first | constructor | cases h
  · intro h; cases h <;> rfl

structure Context where
  site : Site
  asynchronous : Bool
  named : Bool
  deriving Repr

inductive Head where
  | ordinary (usingWord : Names.Spelled)
  | awaited (awaitWord usingWord : Names.Spelled)
  deriving Repr

inductive Introducer : Bool → Head → Prop where
  | ordinary : word.raw "using" = true → Introducer async (.ordinary word)
  | awaited : a.raw "await" = true → u.raw "using" = true → Introducer true (.awaited a u)

def introducer : Bool → Head → Bool
  | _, .ordinary w => w.raw "using"
  | true, .awaited a u => a.raw "await" && u.raw "using"
  | false, .awaited _ _ => false

theorem introducer_iff {async h} : introducer async h = true ↔ Introducer async h := by
  constructor
  · intro good
    cases h with
    | ordinary _ => exact .ordinary good
    | awaited _ _ =>
      cases async with
      | false => cases good
      | true =>
        rw [introducer, Bool.and_eq_true] at good
        exact .awaited good.1 good.2
  · intro valid
    cases valid with
    | ordinary e => exact e
    | awaited e f => rw [introducer, e, f]; rfl

theorem unescaped {async a u} (h : Introducer async (.awaited a u)) :
    async = true ∧ a.escaped = false ∧ u.escaped = false := by
  cases h with
  | awaited x y =>
    unfold Names.Spelled.raw at x y
    cases xs : a.escaped with
    | true => rw [xs] at x; cases x
    | false =>
      cases ys : u.escaped with
      | true => rw [ys] at y; cases y
      | false => exact ⟨rfl, rfl, rfl⟩

inductive Binding where
  | name (word : String) (initialized : Bool)
  | emptyArray | emptyObject
  deriving Repr

def names : List Binding → List String
  | [] => []
  | .name n _ :: bs => n :: names bs
  | _ :: bs => names bs

def localContext (async : Bool) : Bindings.Context := ⟨false, false, async⟩

inductive Initialized (strict async : Bool) : List Binding → Prop where
  | empty : Initialized strict async []
  | cons : Bindings.NameAllowed strict (localContext async) true word →
      Initialized strict async tail → Initialized strict async (.name word true :: tail)

def initialized (strict async : Bool) : List Binding → Bool
  | [] => true
  | .name s true :: bs => Bindings.nameOk strict (localContext async) true s &&
      initialized strict async bs
  | _ => false

theorem Initialized.checked {strict async bs} (h : Initialized strict async bs) :
    initialized strict async bs = true := by
  induction h with
  | empty => rfl
  | cons good _ ih => rw [initialized, good.checked, ih]; rfl

theorem Initialized.sloppy {async bs} (h : Initialized true async bs) :
    Initialized false async bs := by
  induction h with
  | empty => exact .empty
  | cons good _ ih => exact .cons good.sloppy ih

theorem Initialized.every {strict async bs b} (h : Initialized strict async bs)
    (occurs : b ∈ bs) :
    ∃ s, b = .name s true ∧ Bindings.NameAllowed strict (localContext async) true s := by
  induction h with
  | empty => cases occurs
  | cons ok _ ih =>
    cases occurs with
    | head => exact ⟨_, rfl, ok⟩
    | tail _ rest => exact ih rest

structure Claim where
  context : Context
  head : Head
  items : List Binding
  deriving Repr

structure Permitted (strict : Bool) (q : Claim) : Prop where
  location : AllowedSite q.context.site
  enclosingName : q.context.named = true
  spelling : Introducer q.context.asynchronous q.head
  declarations : Initialized strict q.context.asynchronous q.items
  distinct : (names q.items).Nodup
  avoidsLet : "let" ∉ names q.items

def permitted (strict : Bool) (q : Claim) : Bool :=
  siteAllowed q.context.site && q.context.named &&
  introducer q.context.asynchronous q.head &&
  initialized strict q.context.asynchronous q.items &&
  Bindings.distinct (names q.items) && Bindings.fresh "let" (names q.items)

theorem Permitted.checked {strict q} (ok : Permitted strict q) : permitted strict q = true := by
  unfold permitted
  rw [site_iff.mpr ok.location, ok.enclosingName, introducer_iff.mpr ok.spelling,
    ok.declarations.checked, Bindings.distinct_iff.mpr ok.distinct,
    Bindings.fresh_iff.mpr ok.avoidsLet]
  rfl

theorem Permitted.sloppy {q} (h : Permitted true q) : Permitted false q :=
  ⟨h.location, h.enclosingName, h.spelling, h.declarations.sloppy, h.distinct, h.avoidsLet⟩

theorem Permitted.all_initialized {strict q} (ok : Permitted strict q) {b} (found : b ∈ q.items) :
    ∃ s, b = .name s true := by
  obtain ⟨s, shape, _⟩ := ok.declarations.every found
  exact ⟨s, shape⟩

theorem Permitted.forbidden_locations {strict q} (ok : Permitted strict q) :
    q.context.site ≠ .script ∧ q.context.site ≠ .caseClause ∧ q.context.site ≠ .defaultClause := by
  have good := ok.location
  generalize q.context.site = s at good ⊢
  cases good <;> exact ⟨fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h)⟩

end JsProof.Test262.Negative.ResourceErrors
