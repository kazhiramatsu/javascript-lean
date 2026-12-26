import TestNegativeNames

/-!
Local necessary conditions from the ECMAScript 2025 grammar.
§§14.3, 14.7.5 declarations and binding patterns, §15.1 formal parameters, §§15.2–15.9
function definitions, methods, classes and arrow functions.

The observations describe the relevant productions, including *which*
closing delimiter bounds a rest binding. The checks do not use a parser
error as evidence. Contextual names are decoded before comparison.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Bindings

local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

inductive Site where
  | formals | array | object
  deriving Repr

inductive Target where
  | identifier | array | object
  deriving Repr

inductive Following where
  | closing | comma | initializer
  deriving Repr

/-- A function rest parameter is a BindingRestElement. A rest property
    requires a BindingIdentifier even when an array rest element would admit
    a whole BindingPattern. Neither can be followed by a comma or default. -/
inductive RestProduction : Site → Target → Following → Prop where
  | formals : RestProduction .formals t .closing
  | element : RestProduction .array t .closing
  | property : RestProduction .object .identifier .closing

def restOk : Site → Target → Following → Bool
  | .formals, _, .closing | .array, _, .closing | .object, .identifier, .closing => true
  | _, _, _ => false

theorem rest_iff {site target after} :
    restOk site target after = true ↔ RestProduction site target after := by
  constructor
  · intro yes
    cases after <;> cases site <;> cases target <;> first | constructor | cases yes
  · intro h
    cases h <;> rfl

inductive Parameter where
  | simple (name : String)
  | pattern (names : List String)
  | initialized (names : List String)
  | rest (names : List String)
  deriving Repr

def Parameter.bound : Parameter → List String
  | .simple name => [name]
  | .pattern xs | .initialized xs | .rest xs => xs

def boundNames : List Parameter → List String
  | [] => []
  | p :: ps => p.bound ++ boundNames ps

inductive Simple : List Parameter → Prop where
  | empty : Simple []
  | cons : Simple xs → Simple (.simple x :: xs)

def simple : List Parameter → Bool
  | [] => true
  | .simple _ :: ps => simple ps
  | _ => false

theorem simple_iff {ps} : simple ps = true ↔ Simple ps := by
  constructor
  · induction ps with
    | nil => exact fun _ => .empty
    | cons p ps ih =>
      intro h
      cases p with
      | simple _ => exact .cons (ih h)
      | _ => cases h
  · intro h
    induction h with
    | empty => rfl
    | cons _ ih => exact ih

def fresh (name : String) : List String → Bool
  | [] => true
  | x :: xs => if name == x then false else fresh name xs

theorem fresh_iff {name xs} : fresh name xs = true ↔ name ∉ xs := by
  induction xs with
  | nil => exact ⟨fun _ impossible => (nomatch impossible), fun _ => rfl⟩
  | cons x xs ih =>
    unfold fresh
    by_cases eq : name = x
    · cases eq
      have same : (name == name) = true := decide_eq_true rfl
      rw [same]
      exact ⟨fun h => (nomatch h), fun no => False.elim (no (.head _))⟩
    · have diff : (name == x) = false := decide_eq_false eq
      rw [diff]
      constructor
      · intro h mem
        cases mem with
        | head => exact eq rfl
        | tail _ tail => exact ih.mp h tail
      · intro no
        exact ih.mpr fun mem => no (.tail _ mem)

def distinct : List String → Bool
  | [] => true
  | x :: xs => fresh x xs && distinct xs

theorem distinct_iff {xs} : distinct xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
  | cons x xs ih =>
    unfold distinct
    rw [Bool.and_eq_true, fresh_iff, ih, List.nodup_cons]

inductive Definition where
  | function | arrow | method | getter | setter
  deriving Repr

/-- Getters take no parameters. Setters take one FormalParameter, and
    FunctionRestParameter is a separate production. -/
def arity : Definition → List Parameter → Bool
  | .getter, [] => true
  | .setter, [.simple _] | .setter, [.pattern _] | .setter, [.initialized _] => true
  | .getter, _ | .setter, _ => false
  | _, _ => true

inductive CorrectArity : Definition → List Parameter → Prop where
  | fn : CorrectArity .function ps
  | method : CorrectArity .method ps
  | arrow : CorrectArity .arrow ps
  | get : CorrectArity .getter []
  | set : CorrectArity .setter [.simple name]
  | setPattern : CorrectArity .setter [.pattern xs]
  | setDefault : CorrectArity .setter [.initialized xs]

theorem CorrectArity.checked {kind ps} (h : CorrectArity kind ps) : arity kind ps = true := by
  cases h <;> rfl

def Definition.unique : Definition → Bool
  | .function => false
  | _ => true

/-- These restrictions apply in all strict code, in non-simple function
    signatures, and to all arrow heads and methods. A Use Strict Directive in
    the body separately demands a simple list, even inside a class. -/
structure Signature (strict : Bool) (kind : Definition)
    (directive : Bool) (ps : List Parameter) : Prop where
  arity : CorrectArity kind ps
  directiveSimple : directive = true → Simple ps
  alwaysUnique : strict = true ∨ directive = true ∨ kind.unique = true ∨ ¬ Simple ps →
    (boundNames ps).Nodup

def signatureOk (strict : Bool) (kind : Definition)
    (directive : Bool) (ps : List Parameter) : Bool :=
  arity kind ps && (!directive || simple ps) &&
    (!(strict || directive || kind.unique || !simple ps) || distinct (boundNames ps))

private theorem and_true {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  rw [Bool.and_eq_true]

private theorem or_true {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by
  rw [Bool.or_eq_true]

theorem Signature.checked {strict kind directive ps} (h : Signature strict kind directive ps) :
    signatureOk strict kind directive ps = true := by
  unfold signatureOk
  apply and_true.mpr
  refine ⟨and_true.mpr ⟨h.arity.checked, ?_⟩, ?_⟩
  · cases d : directive with
    | false => rfl
    | true => exact simple_iff.mpr (h.directiveSimple d)
  · cases needed : (strict || directive || kind.unique || !simple ps) with
    | false => rfl
    | true =>
      apply distinct_iff.mpr
      apply h.alwaysUnique
      rcases or_true.mp needed with rest | nonSimple
      · rcases or_true.mp rest with first | unique
        · rcases or_true.mp first with yes | yes
          · exact .inl yes
          · exact .inr (.inl yes)
        · exact .inr (.inr (.inl unique))
      · refine .inr (.inr (.inr ?_))
        intro uniform
        rw [simple_iff.mpr uniform] at nonSimple
        cases nonSimple

theorem Signature.weaken {earlier later kind directive ps}
    (h : Signature later kind directive ps) (kept : earlier = true → later = true) :
    Signature earlier kind directive ps := by
  refine ⟨h.arity, h.directiveSimple, ?_⟩
  intro necessary
  exact h.alwaysUnique (necessary.imp_left kept)

/-- Only occurrences that must be identifiers are recorded here. The bare
    operand in `void await;` cannot be an AwaitExpression without an operand.
    A bare yield in a generator default either is forbidden by Contains
    YieldExpression, or is an illegal Identifier. -/
structure Context where
  alwaysStrict : Bool := false
  generator : Bool := false
  asynchronous : Bool := false
  deriving Repr

structure NameAllowed (strict : Bool) (ctx : Context) (binding : Bool) (word : String) : Prop where
  contextual : strict || ctx.alwaysStrict → Names.strictWord word = false
  writable : strict || ctx.alwaysStrict → binding = true → Names.restricted word = false
  gen : ctx.generator = true → (word == "yield") = false
  asyncName : ctx.asynchronous = true → (word == "await") = false

def nameOk (strict : Bool) (ctx : Context) (binding : Bool) (word : String) : Bool :=
  let inStrict := strict || ctx.alwaysStrict
  !(inStrict && Names.strictWord word) &&
    !(inStrict && binding && Names.restricted word) &&
    !(ctx.generator && word == "yield") && !(ctx.asynchronous && word == "await")

theorem NameAllowed.checked {strict ctx binding word} (h : NameAllowed strict ctx binding word) :
    nameOk strict ctx binding word = true := by
  unfold nameOk
  dsimp only
  apply and_true.mpr
  refine ⟨and_true.mpr ⟨?_, ?_⟩, ?_⟩
  · cases strictCode : (strict || ctx.alwaysStrict) with
    | false => rfl
    | true =>
      rw [h.contextual strictCode]
      cases writes : binding with
      | false => rfl
      | true => rw [h.writable strictCode writes]; rfl
  · cases gen : ctx.generator with
    | false => rfl
    | true => rw [h.gen gen]; rfl
  · cases asyncName : ctx.asynchronous with
    | false => rfl
    | true => rw [h.asyncName asyncName]; rfl

theorem NameAllowed.sloppy {ctx binding word} (h : NameAllowed true ctx binding word) :
    NameAllowed false ctx binding word :=
  ⟨fun _ => h.contextual rfl, fun _ => h.writable rfl, h.gen, h.asyncName⟩

inductive Observation where
  | rest (site : Site) (target : Target) (after : Following)
  | params (insideClass : Bool) (kind : Definition) (directive : Bool) (ps : List Parameter)
  | name (ctx : Context) (binding : Bool) (word : String)
  | lexical (names : List String)
  | privateId (adjacent : Bool)
  | superCall (derivedConstructor : Bool)
  deriving Repr

inductive Allowed (strict : Bool) : Observation → Prop where
  | rest : RestProduction site target after → Allowed strict (.rest site target after)
  | params : Signature (strict || inClass) kind directive ps →
      Allowed strict (.params inClass kind directive ps)
  | name : NameAllowed strict ctx binding word → Allowed strict (.name ctx binding word)
  | lexical : "let" ∉ names → Allowed strict (.lexical names)
  | privateId : Allowed strict (.privateId true)
  | superCall : Allowed strict (.superCall true)

def allowed (strict : Bool) : Observation → Bool
  | .rest site target after => restOk site target after
  | .params inClass kind directive ps => signatureOk (strict || inClass) kind directive ps
  | .name ctx binding word => nameOk strict ctx binding word
  | .lexical names => fresh "let" names
  | .privateId adjacent => adjacent
  | .superCall derivedConstructor => derivedConstructor

theorem Allowed.checked {strict q} (h : Allowed strict q) : allowed strict q = true := by
  cases h with
  | rest ok => exact rest_iff.mpr ok
  | params ok => exact ok.checked
  | lexical ok => exact fresh_iff.mpr ok
  | name ok => exact ok.checked
  | _ => rfl

theorem Allowed.sloppy {q} (h : Allowed true q) : Allowed false q := by
  cases h with
  | rest ok => exact .rest ok
  | params ok => exact .params (ok.weaken fun _ => rfl)
  | name ok => exact .name ok.sloppy
  | lexical ok => exact .lexical ok
  | privateId => exact .privateId
  | superCall => exact .superCall

end JsProof.Test262.Negative.Bindings
