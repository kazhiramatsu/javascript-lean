import Test262ValueChoice
import Test262CompoundMissingRules
import ObjectLineage

/-!
Select exactly one GetValue after the condition. Missing references invoke the existing environment resolution with an empty matching chain, and preserve the freshly allocated error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BranchValue
open Values (Tree Datum Text Number)
open GeneratorMeta (V num ascii flag key str unpack repack)
open Objects (Heap Outcome Object ObjectId)
open Objects.Properties (truthy)
open ObjectBox (World State put realm)
open CompoundEnv (initial referenceError ctor)
open CompoundMissing (thrown unbound unbound_exact)
open ValueChoice (eval Runs eval_iff test)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)

inductive Atom where
  | data (d : Datum)
  | name (x : String)
  deriving Lean.ToExpr

structure Branch where
  condition : Atom
  yes : Atom
  no : Atom
  deriving Lean.ToExpr

def Branch.tree (b : Branch) : Tree Atom :=
  .cond (.leaf b.condition) (.leaf b.yes) (.leaf b.no)

def get (h : World) (x : String) := ValueChoice.getLocal x h.extra.locals

theorem sameName (h : World) (x : String) (v : V) : get (put h x v) x = some v := by
  change ValueChoice.getLocal x ((x,v)::h.extra.locals) = _
  rw [ValueChoice.getLocal,ite_eq_left rfl]

theorem otherName (h : World) (x y : String) (v : V) (different : x ≠ y) :
    get (put h x v) y = get h y := by
  change ValueChoice.getLocal y ((x,v)::h.extra.locals) = _
  rw [ValueChoice.getLocal,ite_eq_right different]
  rfl

def read (strict : Bool) : ValueChoice.Action State Atom
  | .data d,h => some (.normal (.primitive d),h)
  | .name x,h =>
    match get h x with
    | some v => some (.normal v,h)
    | none => unbound strict x h none

theorem modes (strict : Bool) (a : Atom) (h : World) :
    read strict a h = read false a h := by
  cases a with
  | data _ => rfl
  | name x =>
    rw [read,read]
    cases get h x with
    | none => exact unbound_exact.trans unbound_exact.symm
    | some _ => rfl

def value (h : World) : Atom → Option V
  | .data d => some (.primitive d)
  | .name x => get h x

theorem read_result (strict : Bool) (a : Atom) (h : World) :
    read strict a h = some (match value h a with
      | none => thrown h
      | some v => (.normal v,h)) := by
  cases a with
  | data _ => rfl
  | name x =>
    rw [read,value]
    cases get h x with
    | none => exact unbound_exact
    | some _ => rfl

def selected (h : World) (b : Branch) : Option V := do
  let v ← value h b.condition
  value h (if truthy v then b.yes else b.no)

theorem choice (strict : Bool) (h : World) (b : Branch) :
    eval (read strict) b.tree h = some (match selected h b with
      | none => thrown h
      | some v => (.normal v,h)) := by
  have first := read_result strict b.condition h
  unfold selected
  cases e : value h b.condition with
  | none =>
    rw [e] at first
    exact (ValueChoice.interrupted (read := read strict) (a := .leaf b.condition) (h := h) first .orOp
      (.leaf b.yes) (.leaf b.yes) (.leaf b.no)).2.1
  | some v =>
    rw [e] at first
    have select := test (read := read strict) (a := .leaf b.condition) (h := h) first (.leaf b.yes) (.leaf b.no)
    rw [Branch.tree,select]
    cases branch : truthy v with
    | true =>
      change read strict b.yes h = some (match value h (if truthy v then b.yes else b.no) with
        | none => thrown h
        | some w => (.normal w,h))
      rw [branch]
      exact read_result strict b.yes h
    | false =>
      change read strict b.no h = some (match value h (if truthy v then b.yes else b.no) with
        | none => thrown h
        | some w => (.normal w,h))
      rw [branch]
      exact read_result strict b.no h

theorem error_iff (strict : Bool) (h : World) (b : Branch) :
    Runs (read strict) b.tree h (thrown h) ↔ selected h b = none := by
  rw [← eval_iff,choice]
  cases selected h b with
  | none => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | some v => constructor <;> intro e <;> cases e

theorem selected_iff (strict : Bool) (h : World) (b : Branch) (v : V) :
    Runs (read strict) b.tree h (.normal v,h) ↔ selected h b = some v := by
  rw [← eval_iff,choice]
  cases selected h b <;> constructor <;> intro e <;> cases e <;> rfl

theorem demanded (h : World) (b : Branch) :
    selected h b = none ↔ value h b.condition = none ∨
      ∃ v, value h b.condition = some v ∧
        value h (if truthy v then b.yes else b.no) = none := by
  unfold selected
  cases value h b.condition with
  | none => exact ⟨fun _ => .inl rfl,fun _ => rfl⟩
  | some v =>
    constructor
    · intro missing
      exact .inr ⟨v,rfl,missing⟩
    · rintro (bad | ⟨w,eq,missing⟩)
      · cases bad
      · cases eq; exact missing

end JsProof.Test262.BranchValue
