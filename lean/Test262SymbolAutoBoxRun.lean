import Test262SymbolMissing
import Test262NumberText

/-! Every group binds one fresh symbol. Each assert.throws callback
creates its own local binding. The symbol allocation history persists
across callbacks, even though temporary wrappers cannot escape. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SymbolAutoBox
open Objects SymbolPrototype
open Values (Number Text Datum)

inductive Property where
  | text (s : Text)
  | concat (a b : Text)
  | numeric (n : Number)
  | constant (c : Symbols.Constant)
  deriving Repr, Lean.ToExpr

def Property.key : Property → Option Key
  | .text s => some (.string s)
  | .concat a b => some (.string (a ++ b))
  | .numeric n => (NumberText.render n).map Key.string
  | .constant c => some (.symbol c.id)

theorem numeric_key (hit : Property.key (.numeric n) = some k) :
    ∃ s, k = .string s ∧ NumericText.toNumber s = some (NumberText.canonical n) := by
  cases rendered : NumberText.render n with
  | none => rw [Property.key,rendered] at hit;cases hit
  | some t =>
    rw [Property.key,rendered] at hit
    cases hit
    exact ⟨_,rfl,NumberText.roundtrip rendered⟩

inductive Action where
  | write (rhs : Datum) (expect : SymbolWrite.Expect)
  | observe (expected : Datum)
  deriving Repr, Lean.ToExpr

structure Command where
  property : Property
  action : Action
  deriving Repr, Lean.ToExpr

def Command.writes (c : Command) : Bool := match c.action with
  | .write .. => true
  | _ => false

def Command.asserts (c : Command) : Bool := match c.action with
  | .write _ .ignore => false
  | _ => true

def Action.check (strict : Bool) : Action → Bool
  | .observe d => Harness.same .undef d
  | .write rhs e => e.check strict rhs

def Action.Proved (strict : Bool) (i : SymbolId) (k : Key) (call : Calls Slots) : Action → Prop
  | .observe d => Get call (withBox i) wrapperId k (.symbol i) 3 (.normal (.primitive d),withBox i)
  | .write rhs e =>
    Objects.Set call (withBox i) wrapperId k (.primitive rhs) (.symbol i) 3 (.normal false,withBox i) ∧
    ∃ out, SymbolMissing.assignment strict call i k (.primitive rhs) = some (out,withBox i) ∧
      e.Satisfied rhs out ∧ Get call (withBox i) wrapperId k (.symbol i) 3 (.normal .undef,withBox i)

def Command.check (strict : Bool) (c : Command) : Bool :=
  match c.property.key with
  | none => false
  | some k => SymbolMissing.free k && c.action.check strict

def Command.Proved (strict : Bool) (i : SymbolId) (c : Command) : Prop :=
  ∃ k, c.property.key = some k ∧ SymbolMissing.Eligible k ∧
    ∀ call : Calls Slots, Action.Proved strict i k call c.action

theorem command (i : SymbolId) (c : Command) (ok : c.check strict = true) :
    c.Proved strict i := by
  rw [Command.check] at ok
  cases hit : c.property.key with
  | none => rw [hit] at ok;cases ok
  | some k =>
    rw [hit,Bool.and_eq_true] at ok
    have eligible := SymbolMissing.eligible ok.1
    refine ⟨_,hit,eligible,?_⟩
    intro call
    have valid := ok.2
    cases act : c.action with
    | observe d =>
      rw [act,Action.check,Harness.same_iff] at valid
      rw [← valid]
      exact SymbolMissing.absent call i eligible
    | write rhs e =>
      rw [act] at valid
      exact ⟨SymbolMissing.denied call i eligible _,_,SymbolMissing.preserves strict call i eligible _,
        SymbolWrite.expects e valid,SymbolMissing.absent call i eligible⟩

structure Group where
  name : String
  description : Option Text
  commands : List Command
  deriving Repr, Lean.ToExpr

def Group.check (strict : Bool) (g : Group) : Bool :=
  g.commands.any Command.writes && g.commands.any Command.asserts && g.commands.all (Command.check strict)

abbrev Program := List Group

def check (strict : Bool) (p : Program) := !p.isEmpty && p.all (Group.check strict)

structure Executed (strict : Bool) (prior : Symbols.Pool) (hist : Symbols.Journal)
    (g : Group) (i : SymbolId) : Prop where
  fresh : ∀ x j, Symbols.find x (Symbols.replay prior hist) = some j → j ≠ i
  allocation : Symbols.find (.localId hist.length g.description)
    (Symbols.replay prior (.create g.description :: hist)) = some i
  boxing : Boxing.Executes realm initial .call (.symbol i)
    ⟨.normal wrapperId,withBox i,[.box (.symbol i) (.normal wrapperId)]⟩
  writes : g.commands.any Command.writes = true
  observes : g.commands.any Command.asserts = true
  events : BigIntMethod.Visits (Command.Proved strict i) g.commands

inductive Runs (strict : Bool) (prior : Symbols.Pool) : Symbols.Journal → Program → Prop where
  | nil : Runs strict prior hist []
  | cons : Executed strict prior hist g i → Runs strict prior (.create g.description :: hist) gs →
      Runs strict prior hist (g :: gs)

theorem history (earlier : Symbols.Earlier prior) (ok : p.all (Group.check strict) = true) :
    Runs strict prior hist p := by
  induction p generalizing hist with
  | nil => exact .nil
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true,Group.check,Bool.and_eq_true,Bool.and_eq_true] at ok
    have fresh := Symbols.creates_fresh earlier hist g.description
    exact .cons ⟨fresh.2,fresh.1,symbol_box _,ok.1.1.1,ok.1.1.2,
      BigIntMethod.all (command _) ok.1.2⟩ (ih ok.2)

def Verified (strict : Bool) (p : Program) : Prop :=
  p.isEmpty = false ∧ ∀ prior, Symbols.Earlier prior → Runs strict prior [] p

theorem verified (ok : check strict p = true) : Verified strict p := by
  rw [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨ok.1,fun _ earlier => history earlier ok.2⟩

end JsProof.Test262.SymbolAutoBox
