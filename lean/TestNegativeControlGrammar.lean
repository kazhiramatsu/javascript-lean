import TestNegativeControlLex

/-!
Static transfer and delimiter requirements for statement fragments.
The stack describes only enclosing statements, never declarations that
have already ended. A class static block and a nested function are explicit
boundaries for loop and switch targets (ECMA-262, 2025, §§14.8–14.13).
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.ControlErrors

inductive Frame where
  | function | staticBlock | named (name : String) | loop (label : Option String) | switch
  deriving Repr

inductive Transfer where
  | returns | exits (label : Option String) | continues (label : Option String)
  deriving Repr

def opens : Frame → Bool
  | .function | .staticBlock => false
  | _ => true

def handles : Frame → Transfer → Bool
  | .function, .returns => true
  | .named x, .exits (some y) => decide (x = y)
  | .loop _, .exits none | .loop _, .continues none | .switch, .exits none => true
  | .loop (some x), .exits (some y)
  | .loop (some x), .continues (some y) => decide (x = y)
  | _, _ => false

inductive Reaches (jump : Transfer) : List Frame → Prop where
  | here : handles frame jump = true → Reaches jump (frame :: rest)
  | outer : opens frame = true → Reaches jump rest → Reaches jump (frame :: rest)

def reaches (jump : Transfer) : List Frame → Bool
  | [] => false
  | frame :: rest => handles frame jump || (opens frame && reaches jump rest)

theorem reaches_iff {jump frames} : reaches jump frames = true ↔ Reaches jump frames := by
  induction frames with
  | nil => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | cons frame rest ih =>
    rw [reaches, Bool.or_eq_true, Bool.and_eq_true, ih]
    constructor
    · rintro (yes | ⟨through, more⟩)
      · exact .here yes
      · exact .outer through more
    · intro h
      cases h with
      | here target => exact Or.inl target
      | outer through more => exact Or.inr ⟨through, more⟩

theorem static_boundary {jump frames} :
    ¬ Reaches jump (.staticBlock :: frames) := by
  intro h
  cases h with
  | here yes => cases jump <;> cases yes
  | outer yes _ => cases yes

theorem function_boundary {jump frames} :
    Reaches jump (.function :: frames) ↔ jump = .returns := by
  constructor
  · intro h
    cases h with
    | here yes => cases jump <;> first | rfl | cases yes
    | outer yes _ => cases yes
  · intro h; cases h; exact .here rfl

theorem named_block {label frames name}
    (ok : Reaches (.continues label) (.named name :: frames)) :
    Reaches (.continues label) frames := by
  cases ok with
  | here yes => cases yes
  | outer _ more => exact more

inductive Required where
  | paren | rightParen | block | handler | whileToken | caseStart | afterVariable | objectSeparator
  deriving Repr

/-- Each of these positions expects a particular class of terminals.
    A variable statement without a semicolon is checked here only when
    there is no ASI continuation at the boundary. -/
inductive Fits : Required → Option T → Prop where
  | paren : Fits .paren (some (.sign '('))
  | rightParen : Fits .rightParen (some (.sign ')'))
  | block : Fits .block (some (.sign '{'))
  | handler : w.raw "catch" = true ∨ w.raw "finally" = true →
      Fits .handler (some (.word w b))
  | whileToken : w.raw "while" = true → Fits .whileToken (some (.word w b))
  | caseStart : w.raw "case" = true ∨ w.raw "default" = true →
      Fits .caseStart (some (.word w b))
  | emptySwitch : Fits .caseStart (some (.sign '}'))
  | variableComma : Fits .afterVariable (some (.sign ','))
  | variableInit : Fits .afterVariable (some (.sign '='))
  | variableEnd : Fits .afterVariable (some (.sign ';'))
  | objectComma : Fits .objectSeparator (some (.sign ','))
  | objectEnd : Fits .objectSeparator (some (.sign '}'))

def fits : Required → Option T → Bool
  | .paren, some (.sign '(') | .rightParen, some (.sign ')') | .block, some (.sign '{') => true
  | .handler, some (.word w _) => w.raw "catch" || w.raw "finally"
  | .whileToken, some (.word w _) => w.raw "while"
  | .caseStart, some (.word w _) => w.raw "case" || w.raw "default"
  | .caseStart, some (.sign '}') => true
  | .afterVariable, some (.sign ',') | .afterVariable, some (.sign '=')
  | .afterVariable, some (.sign ';') => true
  | .objectSeparator, some (.sign ',') | .objectSeparator, some (.sign '}') => true
  | _, _ => false

theorem Fits.checked {kind t} (ok : Fits kind t) : fits kind t = true := by
  cases ok with
  | handler h | caseStart h => rw [fits, Bool.or_eq_true]; exact h
  | whileToken h => exact h
  | _ => rfl

inductive Need where
  | condition | catchParameter | binding | methodName | caseExpression
  | ifStatement | elseStatement | functionName | loopBody | expressionBeforeDebugger
  | operand | label | precedingTry | assignmentTarget | objectColon | statement
  deriving Repr

inductive Gap where
  | throwKeyword | postfixUpdate | beforeElse | numericStatements
  deriving Repr

def expectedGap : Gap → Bool
  | .beforeElse | .numericStatements => true
  | _ => false

inductive Region where
  | module | classBody | derivedConstructor | function | generator
  deriving Repr

inductive Observation where
  | transfer (state : List Frame) (jump : Transfer)
  | required (kind : Required) (next : Option T)
  | missing (role : Need) (present : Bool)
  | gap (role : Gap) (lineBreak : Bool)
  | restricted (site : Region) (available : Bool)
  | classic (semicolons : Nat)
  | switchDefaults (count : Nat)
  | objectSemicolon (present : Bool)
  | forRelational (topLevelIn : Bool)
  | withStatement
  | name (rule : Bindings.Observation)
  | absent (name : String) (bound : List String)
  | privateAccess (name : String) (declared : List String)
  deriving Repr

abbrev Facts := List Observation

inductive Allowed (strict : Bool) : Observation → Prop where
  | transfer : Reaches jump stack → Allowed strict (.transfer stack jump)
  | required : Fits k t → Allowed strict (.required k t)
  | missing : Allowed strict (.missing role true)
  | gap : b = expectedGap role → Allowed strict (.gap role b)
  | restricted : Allowed strict (.restricted role true)
  | classic : Allowed strict (.classic 2)
  | switchDefaults : n ≤ 1 → Allowed strict (.switchDefaults n)
  | objectSemicolon : Allowed strict (.objectSemicolon false)
  | forRelational : Allowed strict (.forRelational false)
  | withStatement : strict = false → Allowed strict .withStatement
  | name : Bindings.Allowed strict q → Allowed strict (.name q)
  | absent : name ∉ names → Allowed strict (.absent name names)
  | privateAccess : name ∈ names → Allowed strict (.privateAccess name names)

def allowed (strict : Bool) : Observation → Bool
  | .transfer frames jump => reaches jump frames
  | .required slot t => fits slot t
  | .missing _ present | .restricted _ present => present
  | .gap role split => decide (split = expectedGap role)
  | .classic n => decide (n = 2)
  | .switchDefaults n => decide (n ≤ 1)
  | .objectSemicolon b | .forRelational b => !b
  | .withStatement => !strict
  | .name q => Bindings.allowed strict q
  | .absent name names => Bindings.fresh name names
  | .privateAccess name names => !Bindings.fresh name names

theorem Allowed.checked {strict q} (h : Allowed strict q) : allowed strict q = true := by
  cases h with
  | transfer ok => exact reaches_iff.mpr ok
  | required ok => exact ok.checked
  | gap yes => exact decide_eq_true yes
  | switchDefaults yes => exact decide_eq_true yes
  | name ok => exact ok.checked
  | absent ok => exact Bindings.fresh_iff.mpr ok
  | @privateAccess names name ok =>
    rw [allowed]
    cases no : Bindings.fresh name names with
    | false => rfl
    | true => exact False.elim (Bindings.fresh_iff.mp no ok)
  | withStatement no => cases no; rfl
  | _ => rfl

theorem Allowed.sloppy {q} (h : Allowed true q) : Allowed false q := by
  cases h with
  | transfer ok => exact .transfer ok
  | required ok => exact .required ok
  | gap yes => exact .gap yes
  | switchDefaults yes => exact .switchDefaults yes
  | name ok => exact .name ok.sloppy
  | absent ok => exact .absent ok
  | privateAccess ok => exact .privateAccess ok
  | withStatement bad => cases bad
  | _ => constructor

end JsProof.Test262.Negative.ControlErrors
