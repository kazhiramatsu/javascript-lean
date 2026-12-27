import Test262ArgumentDefaultsRead

/-!
FunctionDeclarationInstantiation in the pure initialization fragment.
Every indexed initializer reads the original actual list, including values
later than the formal under evaluation. The actuals heap is made first.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentDefaults
open Values Objects

open DescriptorScripts (Statement lookup bindName)

def constant (v : Lit) : Val := .primitive v.value
def number (n : Nat) : Val := constant (.whole false n)

def KeyRef.read (actuals : List Val) : KeyRef → Val
  | .index i => (Arguments.atIndex actuals i).getD .undef
  | .size => number actuals.length

def Init.read (actuals : List Val) : Init → Val
  | .literal v => constant v
  | .argument k => k.read actuals

def Formal.resolve (f : Formal) (actuals : List Val) (value : Val) : Val :=
  match value with
  | .primitive .undef =>
    match f.init with
    | none => .undef
    | some e => e.read actuals
  | other => other

def bindAll (actuals : List Val) : List Formal → List Val → List Val
  | [],_ => []
  | f :: fs,rest => f.resolve actuals (rest.head?.getD .undef) ::
                    bindAll actuals fs rest.tail

inductive Initialized (actuals : List Val) :
    List Formal → List Val → List Val → Prop where
  | done : Initialized actuals [] rest []
  | next {f : Formal} {rest : List Val} :
    Initialized actuals tail rest.tail later →
    Initialized actuals (f :: tail) rest
      (f.resolve actuals (rest.head?.getD .undef) :: later)

theorem initialized (actuals : List Val) (params : List Formal) (remaining : List Val) :
    Initialized actuals params remaining (bindAll actuals params remaining) := by
  induction params generalizing remaining with
  | nil => exact .done
  | cons _ _ ih => exact .next (ih _)

theorem Initialized.count {vs ps rest bound}
    (ok : Initialized vs ps rest bound) : bound.length = ps.length := by
  induction ok with
  | done => rfl
  | next _ ih => exact congrArg Nat.succ ih

theorem present (f : Formal) (args : List Val) (x : Val) (ok : x ≠ .undef) :
    f.resolve args x = x := by
  cases x with
  | primitive v =>
    cases v <;> first | rfl | exact False.elim (ok rfl)
  | _ => rfl

theorem reads_actual (x : String) (k : KeyRef) (args : List Val) :
    (Formal.mk x (some (.argument k))).resolve args .undef = k.read args := rfl

theorem same_fallback (x : String) (v : Lit) (args : List Val) (supplied : Val) :
    UnmappedScripts.fallback (.constant v) supplied =
      some ((Formal.mk x (some (.literal v))).resolve args supplied) := by
  cases supplied with
  | primitive val => cases val <;> rfl
  | _ => rfl

def Program.values (p : Program) := p.actuals.map constant
def Program.bound (p : Program) := bindAll p.values p.params p.values

-- The setup switch is the choice of argument map and callee descriptor.
-- Body strictness is selected separately at invocation.
def Program.setup (p : Program) (h : Store) (i : ObjectId) : Frame :=
  ArgumentScripts.setup true ⟨p.names,[],[]⟩ p.bound (bindName h p.counter (number 0)) i

def Program.beginCall (p : Program) : Option Frame := do
  let (.normal (.object i),h) ← DescriptorScripts.actuals DescriptorScripts.fresh p.values | none
  return p.setup h i

def Entered (p : Program) (m : Frame) : Prop :=
  Initialized p.values p.params p.values p.bound ∧
  ∃ i h, DescriptorScripts.actuals DescriptorScripts.fresh p.values =
    some (.normal (.object i),h) ∧ m = p.setup h i

theorem entered {p m} (ok : Program.beginCall p = some m) : Entered p m := by
  rw [Program.beginCall] at ok
  obtain ⟨⟨out,h⟩,created,ok⟩ := Defaults.splitBind ok
  cases out with
  | normal v =>
    cases v with
    | object i => cases ok; exact ⟨initialized _ _ _,i,h,created,rfl⟩
    | _ => cases ok
  | _ => cases ok

theorem Entered.unmapped {p m} (entry : Entered p m) : m.links = [] := by
  obtain ⟨_,_,_,_,rfl⟩ := entry
  exact ArgumentScripts.strict_unmapped ..
end JsProof.Test262.ArgumentDefaults
