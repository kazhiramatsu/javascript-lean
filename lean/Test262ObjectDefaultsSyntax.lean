import Test262Defaults

/-!
A fresh object literal installs one ordinary or generator method. A prior
literal declaration of the same var binding is permitted. Closing over that
binding does not copy its old value. Actuals and defaults see the final
binding subject to ordinary formal shadowing and the temporal dead zone.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ObjectDefaults
open Values
open Defaults (Item Input Initializer Formal Callee Call Action Post Globals
  Env Status Expected Event Bound Chosen Ran Delivered Launch Completes
  Started Checked splitBind actuals lookup)

abbrev Tokens := Defaults.Tokens
abbrev lexAll := Defaults.lexAll

structure Program where
  setup : Globals
  owner : String
  member : String
  generator : Bool
  params : List Formal
  body : List Action
  call : Call
  aliasName : Option String
  post : List Defaults.Post
  deriving Repr, DecidableEq, Lean.ToExpr

-- This tag represents the single method-bearing object. No prior allocation
-- can have this tag. Setup object IDs are the checked variable names.
def tag : String := "#holder"
def holder : Item := .obj tag

def available : Globals → Bool
  | [] => true
  | (_,v)::rest => decide (v ≠ holder) && available rest

def Program.distinct (p : Program) : Bool :=
  Defaults.Read.unique (p.setup.map Prod.fst) &&
  Defaults.Read.unique (p.params.map Formal.name) &&
  (match p.aliasName with
   | none => true
   | some alias => !Defaults.Read.present alias (p.owner :: p.setup.map Prod.fst))

def Program.valid (p : Program) : Bool :=
  p.distinct && available p.setup && !p.post.isEmpty

-- The shared method-path flag selects a direct own property, as opposed
-- to a property reached through .prototype. There is no class in this AST.
def callee (owner member : String) (gen : Bool) : Callee :=
  ⟨owner,.method true gen member⟩

def Program.installed (p : Program) : Globals := (p.owner,holder)::p.setup

def Program.core (p : Program) : Defaults.Program :=
  ⟨p.installed,callee p.owner p.member p.generator,p.params,p.body,p.call,p.aliasName,p.post⟩

theorem path (p : Program) : p.core.callee.path =
    [.word p.owner,.dot,.word p.member] := rfl

theorem deferred (p : Program) : p.core.callee.site.deferred = p.generator := by
  cases p with
  | mk _ _ _ gen _ _ _ _ _ => cases gen <;> rfl

theorem fresh {g : Globals} (ok : available g = true) {x v}
    (old : (x,v) ∈ g) : v ≠ holder := by
  induction g with
  | nil => cases old
  | cons pair rest ih =>
    obtain ⟨name,value⟩ := pair
    rw [available,Bool.and_eq_true] at ok
    cases old with
    | head => exact of_decide_eq_true ok.1
    | tail _ next => exact ih ok.2 next

theorem Program.new_identity {p : Program} (ok : p.valid = true) {x v}
    (old : (x,v) ∈ p.setup) : v ≠ holder := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact fresh ok.1.2 old

theorem Program.globals {p : Program} (ok : p.valid = true) :
    (p.setup.map Prod.fst).Nodup ∧ (p.params.map Formal.name).Nodup := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,distinct,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨Defaults.Read.unique_iff.mp ok.1.1.1.1,Defaults.Read.unique_iff.mp ok.1.1.1.2⟩

theorem installed_here (p : Program) : Defaults.lookup p.owner p.installed = some holder := by
  rw [Program.installed,Defaults.lookup,ite_eq_left rfl]

theorem installed_other {p : Program} {x : String} (ne : x ≠ p.owner) :
    Defaults.lookup x p.installed = Defaults.lookup x p.setup := by
  rw [Program.installed,Defaults.lookup,ite_eq_right ne]

theorem argument_read (p : Program) :
    Defaults.Input.eval ⟨p.installed,[]⟩ (.localRef p.owner) = some (.value holder) := by
  simp [Defaults.Input.eval,Env.read,Env.cell,Defaults.lookup,Program.installed]

theorem parameter_tdz {p : Program} (shadow : p.owner ∈ p.params.map Formal.name) :
    (Env.enter p.installed p.params).read p.owner = some (.raised .reference) :=
  Defaults.initial_tdz shadow _
end JsProof.Test262.ObjectDefaults
