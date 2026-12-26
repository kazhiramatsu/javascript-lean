import TestNegativeParameters

/-!
Necessary conditions for top-level class declarations and expressions.
ECMAScript 2025 §§8.1, 11.2.2, 12.7, 13.5.1.1, 15.7.1 and 15.7.8.
A bounded concrete grammar supplies the observations in TestNegativeClasses.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Classes

local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

inductive Key where
  | publicName (name : String)
  | privateName (name : String)
  | computed
  deriving Repr

inductive Role where
  | field | plain | special | getter | setter
  deriving Repr

structure Element where
  key : Key
  role : Role
  isStatic : Bool
  deriving Repr

/-- Computed property names are not literal prototype names. The static
    method named constructor is not an instance constructor. -/
def Element.constructor (x : Element) : Bool :=
  match x.key with
  | .publicName name => !x.isStatic && name == "constructor"
  | _ => false

inductive Eligible : Element → Prop where
  | computed : Eligible ⟨.computed, k, s⟩
  | privateName : w ≠ "constructor" → Eligible ⟨.privateName w, k, s⟩
  | instanceName : w ≠ "constructor" → Eligible ⟨.publicName w, k, false⟩
  | ordinary : Eligible ⟨.publicName "constructor", .plain, false⟩
  | staticField : w ≠ "prototype" → w ≠ "constructor" → Eligible ⟨.publicName w, .field, true⟩
  | staticMethod : w ≠ "prototype" → k ≠ .field → Eligible ⟨.publicName w, k, true⟩

def eligible : Element → Bool
  | ⟨.computed, _, _⟩ => true
  | ⟨.privateName w, _, _⟩ => !(w == "constructor")
  | ⟨.publicName _, .plain, false⟩ => true
  | ⟨.publicName w, _, false⟩ => !(w == "constructor")
  | ⟨.publicName w, .field, true⟩ => !(w == "prototype") && !(w == "constructor")
  | ⟨.publicName w, _, true⟩ => !(w == "prototype")

private theorem different {a b : String} (h : a ≠ b) : (a == b) = false := decide_eq_false h

theorem Eligible.checked {e} (h : Eligible e) : eligible e = true := by
  cases h with
  | computed | ordinary => rfl
  | privateName ne => dsimp only [eligible]; rw [different ne]; rfl
  | @instanceName w k ne =>
    cases k <;> first | rfl | (dsimp only [eligible]; rw [different ne]; rfl)
  | staticField a b => dsimp only [eligible]; rw [different a, different b]; rfl
  | @staticMethod w k a b =>
    cases k <;> first | exact False.elim (b rfl) | (dsimp only [eligible]; rw [different a]; rfl)

inductive Accessors : Role → Role → Prop where
  | getSet : Accessors .getter .setter
  | setGet : Accessors .setter .getter

def accessors : Role → Role → Bool
  | .getter, .setter | .setter, .getter => true
  | _, _ => false

theorem accessors_iff {a b} : accessors a b = true ↔ Accessors a b := by
  constructor
  · intro h
    cases a <;> cases b <;> first | constructor | cases h
  · intro h; cases h <;> rfl

structure Compatible (x y : Element) : Prop where
  constructors : x.constructor = true → y.constructor = true → False
  privateNames : ∀ w, x.key = .privateName w → y.key = .privateName w →
    x.isStatic = y.isStatic ∧ Accessors x.role y.role

def privateOk (x y : Element) : Bool :=
  match x.key, y.key with
  | .privateName a, .privateName b =>
    !(a == b) || (decide (x.isStatic = y.isStatic) && accessors x.role y.role)
  | _, _ => true

def compatible (x y : Element) : Bool :=
  !(x.constructor && y.constructor) && privateOk x y

theorem Compatible.checked {x y} (h : Compatible x y) : compatible x y = true := by
  unfold compatible
  rw [Bool.and_eq_true]
  constructor
  · cases a : x.constructor with
    | false => rfl
    | true =>
      cases b : y.constructor with
      | false => rfl
      | true => exact False.elim (h.constructors a b)
  · unfold privateOk
    cases a : x.key <;> cases b : y.key <;> try rfl
    case privateName.privateName u v =>
      by_cases same : u = v
      · cases same
        obtain ⟨parity, pair⟩ := h.privateNames u a b
        have eq : (u == u) = true := decide_eq_true rfl
        change (!(u == u) || (decide (x.isStatic = y.isStatic) && accessors x.role y.role)) = true
        rw [eq, decide_eq_true parity, accessors_iff.mpr pair]
        rfl
      · change (!(u == v) || (decide (x.isStatic = y.isStatic) && accessors x.role y.role)) = true
        rw [different same]; rfl

/-- A third declaration of the same private name cannot participate in
    three pairwise-compatible getter/setter pairs. -/
theorem no_triple {x y z : Element} {w : String}
    (a : x.key = .privateName w) (b : y.key = .privateName w) (c : z.key = .privateName w)
    (ab : Compatible x y) (ac : Compatible x z) : ¬ Compatible y z := by
  intro bc
  have p := (ab.privateNames w a b).2
  have q := (ac.privateNames w a c).2
  have r := (bc.privateNames w b c).2
  revert p q r
  generalize x.role = i
  generalize y.role = j
  generalize z.role = k
  intro p q r
  cases p <;> cases q <;> cases r

/-- Only the outermost reference matters. Parentheses around the entire
    deletion operand recurse. A following public property is different. -/
inductive Reference where
  | publicMember
  | privateMember (name : String)
  | grouped (inner : Reference)
  deriving Repr

inductive Deletable : Reference → Prop where
  | ordinary : Deletable .publicMember
  | grouped : Deletable x → Deletable (.grouped x)

def deletable : Reference → Bool
  | .publicMember => true
  | .privateMember _ => false
  | .grouped x => deletable x

theorem deletable_iff {x} : deletable x = true ↔ Deletable x := by
  constructor
  · induction x with
    | publicMember => exact fun _ => .ordinary
    | privateMember _ => intro h; cases h
    | grouped _ ih => exact fun h => .grouped (ih h)
  · intro h
    induction h with
    | ordinary => rfl
    | grouped _ ih => exact ih

/-- A lexical arrow (including arrows inside arrows) does not bind its
    own arguments or super reference. An ordinary function shields the
    surrounding field from the ContainsArguments check. -/
inductive Occurrence where
  | identifier (word : String)
  | superCall
  | nested (child : Occurrence)
  | arrow (child : Occurrence)
  | function (child : Occurrence)
  deriving Repr

inductive FieldSafe : Occurrence → Prop where
  | identifier : s ≠ "arguments" → FieldSafe (.identifier s)
  | nested : FieldSafe x → FieldSafe (.nested x)
  | arrow : FieldSafe x → FieldSafe (.arrow x)
  | function : FieldSafe (.function x)

def fieldSafe : Occurrence → Bool
  | .identifier s => !(s == "arguments")
  | .superCall => false
  | .nested x | .arrow x => fieldSafe x
  | .function _ => true

theorem fieldSafe_iff {x} : fieldSafe x = true ↔ FieldSafe x := by
  constructor
  · induction x with
    | identifier word =>
      intro h
      apply FieldSafe.identifier
      intro eq
      cases eq
      cases h
    | superCall => intro h; cases h
    | nested _ ih => exact fun h => .nested (ih h)
    | arrow _ ih => exact fun h => .arrow (ih h)
    | function _ _ => exact fun _ => .function
  · intro h
    induction h with
    | identifier ne => unfold fieldSafe; rw [different ne]; rfl
    | nested _ ih | arrow _ ih => exact ih
    | function => rfl

inductive Observation where
  | element (e : Element)
  | pair (a b : Element)
  | erase (ref : Reference)
  | initializer (occurrence : Occurrence)
  | resolved (name : String) (environment : List String)
  | privateToken (adjacent : Bool)
  | escapeStart (value : Nat)
  | superKey (publicKey : Bool)
  | superCall (derivedConstructor : Bool)
  | fieldBoundary (separated : Bool)
  deriving Repr

/-- Private name lookup uses the complete lexical environment of the
    enclosing class. It does not inherit private names from a superclass. -/
inductive Allowed : Observation → Prop where
  | element : Eligible e → Allowed (.element e)
  | pair : Compatible a b → Allowed (.pair a b)
  | erase : Deletable x → Allowed (.erase x)
  | initializer : FieldSafe x → Allowed (.initializer x)
  | resolved : w ∈ env → Allowed (.resolved w env)
  | privateToken : Allowed (.privateToken true)
  | escapeStart : n ≠ 0 → n ≠ 35 → n ≠ 8204 → n ≠ 8205 → Allowed (.escapeStart n)
  | superKey : Allowed (.superKey true)
  | superCall : Allowed (.superCall true)
  | fieldBoundary : Allowed (.fieldBoundary true)

def allowed : Observation → Bool
  | .element e => eligible e
  | .pair a b => compatible a b
  | .erase ref => deletable ref
  | .initializer occurrence => fieldSafe occurrence
  | .resolved name env => !Bindings.fresh name env
  | .escapeStart n => decide (n ≠ 0) && decide (n ≠ 35) && decide (n ≠ 8204) && decide (n ≠ 8205)
  | .privateToken ok | .superKey ok | .superCall ok | .fieldBoundary ok => ok

theorem Allowed.checked {q} (h : Allowed q) : allowed q = true := by
  cases h with
  | element ok => exact ok.checked
  | pair ok => exact ok.checked
  | erase ok => exact deletable_iff.mpr ok
  | initializer ok => exact fieldSafe_iff.mpr ok
  | @resolved env w mem =>
    dsimp only [allowed]
    cases fresh : Bindings.fresh w env with
    | false => rfl
    | true => exact False.elim ((Bindings.fresh_iff.mp fresh) mem)
  | escapeStart a b c d =>
    dsimp only [allowed]
    rw [decide_eq_true a, decide_eq_true b, decide_eq_true c, decide_eq_true d]; rfl
  | _ => rfl

def pairs : List Element → List Observation
  | [] => []
  | x :: xs => (xs.map (Observation.pair x)) ++ pairs xs

theorem inMap {x : α} {xs : List α} (f : α → β) (h : x ∈ xs) : f x ∈ xs.map f := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem inFlatMap {x : α} {xs : List α} {y : β} (f : α → List β) (h : x ∈ xs)
    (found : y ∈ f x) : y ∈ xs.flatMap f := by
  induction h with
  | head => exact List.mem_append_left _ found
  | tail _ _ ih => exact List.mem_append_right _ ih

theorem pairs_sound {es} (h : ∀ q, q ∈ pairs es → Allowed q) : es.Pairwise Compatible := by
  induction es with
  | nil => exact .nil
  | cons e rest ih =>
    change ∀ q, q ∈ rest.map (Observation.pair e) ++ pairs rest → Allowed q at h
    apply List.Pairwise.cons
    · intro b mem
      have ok := h (.pair e b) (List.mem_append_left _ (inMap (Observation.pair e) mem))
      cases ok with
      | pair compatible => exact compatible
    · exact ih fun q mem => h q (List.mem_append_right _ mem)

end JsProof.Test262.Negative.Classes
