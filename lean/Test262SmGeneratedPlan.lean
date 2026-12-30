import Test262SmGeneratedRules

/-!
Generate every observation in loop order. A fragment is first tried through a dynamic constructor, then direct eval and finally indirect eval. An error object from the next callback cannot reuse any earlier error identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGenerated
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def bindings (d : Decl) : List Fragment :=
  [.binding d .colon,.binding d .bare,.binding d .comma,.binding d .init]

def pairs (d : Option Decl) : List Head → List Fragment
  | [] => []
  | h::hs => .loop d h .classic :: .loop d h .forIn :: pairs d hs

def product (hs : List Head) : List (Option Decl) → List Fragment
  | [] => []
  | d::ds => pairs d hs ++ product hs ds

def declarations : List Decl → List Fragment
  | [] => []
  | d::ds => bindings d ++ declarations ds

theorem pair_count (d hs) : (pairs d hs).length = hs.length*2 := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [pairs,List.length_cons,List.length_cons,ih,List.length_cons,Nat.succ_mul]

theorem product_count (ds hs) :
    (product hs ds).length = ds.length*(hs.length*2) := by
  induction ds with
  | nil => rw [product,List.length_nil,List.length_nil,Nat.zero_mul]
  | cons d ds ih =>
    rw [product,List.length_append,pair_count,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem binding_count (ds) : (declarations ds).length = ds.length*4 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [declarations,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    rfl

inductive Program where
  | basic (arrow : Bool) (fixed : List Fragment) (ds : List Decl)
  | loops (ds : List (Option Decl)) (hs : List Head)
  deriving Repr, Lean.ToExpr

def Program.inputs : Program → List Fragment
  | .basic _ fixed ds => fixed ++ declarations ds
  | .loops ds hs => .noHead::product hs ds

def Program.cost : Program → Nat
  | .basic _ fixed ds => (fixed.length + ds.length*4)*3
  | .loops ds hs => (ds.length*(hs.length*2)+1)*3

theorem cost_eq (p : Program) : p.cost = p.inputs.length*3 := by
  cases p with
  | basic => rw [Program.cost,Program.inputs,List.length_append,binding_count]
  | loops => rw [Program.cost,Program.inputs,List.length_cons,product_count]

def Program.profile : Program → Profile
  | .basic .. => .ordinary
  | .loops .. => .generator

def eligible (profile : Profile) (f : Fragment) := decide (f.kind = profile) && f.bad

inductive RunsFrom (profile : Profile) : List Fragment → World → World → Prop where
  | done : RunsFrom profile [] h h
  | next {f : Fragment} (guarded : f.kind = profile) (tests : Triplet f)
      (ctor : SmCaught.Checked h c)
      (direct : SmCaught.Checked c d)
      (indirect : SmCaught.Checked d i)
      (rest : RunsFrom profile xs i t) : RunsFrom profile (f::xs) h t

theorem runs_iff {xs : List Fragment} (ready : SmCaught.Ready h) :
    xs.all (eligible profile) = true ↔ ∃ t, RunsFrom profile xs h t := by
  constructor
  · induction xs generalizing h with
    | nil => exact fun _ => ⟨h,.done⟩
    | cons x xs ih =>
      rw [List.all_cons,Bool.and_eq_true,eligible,Bool.and_eq_true,decide_eq_true_eq,triplet_iff]
      rintro ⟨⟨aligned,tests⟩,ok⟩
      obtain ⟨t,tail⟩ := ih ready.after.after.after ok
      exact ⟨t,.next aligned tests ready.caught ready.after.caught ready.after.after.caught tail⟩
  · rintro ⟨t,ok⟩
    clear ready
    induction ok with
    | done => rfl
    | next aligned tests _ _ _ _ again =>
      rw [List.all_cons,Bool.and_eq_true,eligible,Bool.and_eq_true,decide_eq_true_eq,triplet_iff]
      exact ⟨⟨aligned,tests⟩,again⟩

theorem RunsFrom.steps (ok : RunsFrom profile xs h t) :
    SmCaught.Checks (xs.length*3) h t := by
  induction ok with
  | done => exact .zero
  | next _ _ ctor direct indirect _ tail =>
    rw [List.length_cons,Nat.succ_mul]
    exact .succ ctor (.succ direct (.succ indirect tail))

theorem RunsFrom.reached (ok : RunsFrom profile xs h t) (hit : x ∈ xs) :
    x.kind = profile ∧ Invalid x.grammar x.source ∧ Invalid .script x.script ∧
    SmCaught.Rejected (rejects x) x.script := by
  induction ok with
  | done => cases hit
  | next aligned tests _ _ _ _ ih =>
    cases hit with
    | head => exact ⟨aligned,tests.1,tests.2.2⟩
    | tail _ rest => exact ih rest

end JsProof.Test262.SmGenerated
