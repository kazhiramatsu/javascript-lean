import Test262RegExpLexicalMatchGet

/-! Every statement runs in one increasing lexical history. A
read-before-initialization, missing call or failed comparison cannot
provide a proof of the final environment. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLexicalMatch
open Objects
open TopLevel (Env)
open PrimitiveHome (key)
open RegExpTrack (start Started started)

def execute (e : Env) (u : Store) : List Statement → Option (Env × Store)
  | [] => some (e,u)
  | .bind n x :: rest => do
    let (v,t) ← value e u x
    let f ← e.initialize (key n) v
    execute f t rest
  | .compare o :: rest => if confirm e u o = some true then execute e u rest else none

inductive Ran (strict : Bool) : Env → Store → List Statement → Env → Store → Prop where
  | done : Ran strict e u [] e u
  | bind : ValueOf strict e u x v t → Initialized strict e n v f →
      Ran strict f t rest g w → Ran strict e u (.bind n x :: rest) g w
  | compare : Confirmed strict e u o → Ran strict e u rest g w →
      Ran strict e u (.compare o :: rest) g w

theorem ran (strict : Bool) (ok : execute e u rows = some (g,w)) :
    Ran strict e u rows g w := by
  induction rows generalizing e u with
  | nil => cases ok;exact .done
  | cons row rest ih =>
    cases row with
    | bind n x =>
      obtain ⟨⟨v,t⟩,got,more⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨f,hit,done⟩ := Assign.bind_some_iff.mp more
      exact .bind (value_of strict got) (stored strict hit) (ih done)
    | compare o =>
      rw [execute] at ok
      split at ok
      next yes => exact .compare (confirmed strict yes) (ih ok)
      next => cases ok

theorem target_same (ok : Ran strict e u rows g w) : e.target = g.target := by
  induction ok with
  | done => rfl
  | bind _ init _ ih => exact init.unmodified.trans ih
  | compare _ _ ih => exact ih

def run (c : Program) := do
  let e ← start initial.realm.heap c.fixed (names c.rows)
  execute e initial c.rows

def check (c : Program) := (run c).isSome

def Verified (c : Program) :=
  ∃ g w, ∀ strict, ∃ e, Started initial.realm.heap strict c.fixed (names c.rows) e ∧
    Ran strict e initial c.rows g w ∧ e.target = g.target

theorem verified (ok : check c = true) : Verified c := by
  cases result : run c with
  | none => rw [check,result] at ok;cases ok
  | some pair =>
    obtain ⟨g,w⟩ := pair
    obtain ⟨e,ready,done⟩ := Assign.bind_some_iff.mp result
    exact ⟨g,w,fun strict => ⟨e,started strict ready,ran strict done,target_same (ran strict done)⟩⟩

end JsProof.Test262.RegExpLexicalMatch
