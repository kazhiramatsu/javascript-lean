import Test262StringSplitConstructCall
import Test262StringSplitProbeArguments

/-! Independent heap witnesses for the same output text sequence.
The lexical let binding is initialized exactly at construction. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitConstruct
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey)

open Strings.Protocol (Edition)
open TopLevel (Env)

structure Program where
  name : String
  localName : String
  arg : StringSplitProbe.Expr
  suffix : Text
  separator : Text
  expected : List Text
  deriving Lean.ToExpr

def outer (p : Program) : Env :=
  ⟨{properties := [(key p.name,.data (.object ctor) true true false)]},[]⟩

def bound (p : Program) (i : ObjectId) :=
  let k := key p.localName
  let e := (outer p).push k ⟨none,true⟩
  ∃ u, e.initialize k (.object i) = some u ∧
    ∀ strict, e.read (.script strict) k = none ∧ u.read (.script strict) k = some (.object i)

theorem initialized (p : Program) (i : ObjectId) : bound p i :=
  ⟨_,TopLevel.initialize_head _ _ _ _,fun _ =>
    ⟨TopLevel.read_head ..,TopLevel.read_head ..⟩⟩

def inspect (p : Program) (x : Captured) (h : World) (ed : Edition) : Option World := do
  let (xs,u) ← apply ed x h p.separator
  guard (decide (xs = p.expected))
  compare u xs p.expected

def Inspect (p : Program) (x : Captured) (h : World) (ed : Edition) :=
  ∃ u v, Applied ed x h p.separator p.expected u ∧ Compared u p.expected p.expected v

theorem inspected (ok : inspect p x h ed = some v) : Inspect p x h ed := by
  obtain ⟨⟨xs,u⟩,call,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,same,seen⟩ := Assign.bind_some_iff.mp rest
  have eq := of_decide_eq_true (GeneratorMeta.guarded same)
  subst xs
  exact ⟨u,v,applied call,compared seen⟩

def check (p : Program) :=
  match construct p.name p.arg.value p.suffix with
  | some (x,h) => (inspect p x h .es2025).isSome && (inspect p x h .tc39_3009).isSome
  | none => false

def Verified (p : Program) :=
  (∀ h, p.arg.code.eval h = some (.primitive p.arg.value,h)) ∧
    ∃ x h, Constructed p.name p.arg.value p.suffix x h ∧ bound p x.owner ∧
    ∀ ed, Inspect p x h ed

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next x h built =>
    rw [Bool.and_eq_true] at ok
    refine ⟨p.arg.pure,x,h,constructed built,initialized p x.owner,?_⟩
    intro ed
    cases ed with
    | es2025 =>
      cases res : inspect p x h .es2025 with
      | some => exact inspected res
      | none => rw [res] at ok;cases ok.1
    | tc39_3009 =>
      cases res : inspect p x h .tc39_3009 with
      | some => exact inspected res
      | none => rw [res] at ok;cases ok.2
  next => cases ok

end JsProof.Test262.StringSplitConstruct
