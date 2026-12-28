import Test262ComputedAsyncScan

/-!
The only new tokens in the shared class reader are transient function keys. Every name-bearing declaration and assertion must account for one such occurrence in order. No arrow is ever called as part of key evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedAsync
open Values (Text)
open Classes.DecimalKeys (splitBind)
open Classes.WithComputed (Token Kind SourceFunction Program Expression Global Prim)
open Classes.WithComputed.FunctionSource (Part take expected take_source)

open Classes.WithComputed (State Item Assertion Receiver Access observe)
open Classes.WithComputed (referenceKey safeKey keyOf)

abbrev Program := Classes.WithComputed.Program

def asFunction : Classes.WithComputed.Kind → Option SourceFunction
  | .functionKey f => some f
  | _ => none

def names : Tokens → List SourceFunction
  | [] => []
  | t :: ts => match asFunction t.kind with
    | some f => f::names ts
    | none => names ts

theorem seen {line cs ts f}
    (ok : Scanned line cs ts) (mem : f ∈ names ts) :
    ∃ input chars rest, input = chars ++ rest ∧ take parts input = some (chars,rest) ∧
      f.spelling = chars.map Char.toNat ∧
      AsyncSourceText.stringify (.literal f.spelling) = some (chars.map Char.toNat) := by
  induction ok with
  | empty => cases mem
  | space _ _ ih => exact ih mem
  | @next c line xs t rest ts _ step _ ih =>
    rw [names] at mem
    cases eq : asFunction t.kind with
    | none => rw [eq] at mem; exact ih mem
    | some g =>
      rw [eq] at mem
      cases mem with
      | tail _ present => exact ih present
      | head =>
        obtain ⟨kind,mark⟩ := t
        change asFunction kind = _ at eq
        cases kind with
        | functionKey x =>
          cases eq
          obtain ⟨chars,split,took,source,text⟩ := spelling (arrow step).2
          exact ⟨_,chars,_,split,took,source,text⟩
        | _ => cases eq

def declarations : List Item → Option (List SourceFunction)
  | [] => some []
  | i::is => do
    let .functionKey f := i.key | none
    pure (f::(← declarations is))

def reads : List Assertion → Option (List SourceFunction)
  | [] => some []
  | a::as => do
    let none := a.before | none
    let .access _ (.functionKey f) _ _ := a.actual | none
    pure (f::(← reads as))

def projected (p : Program) : Option (List SourceFunction) := do
  let .empty := p.global | none
  let ds ← declarations p.items
  let rs ← reads p.statements
  pure (ds ++ rs)

def parse (ts : Tokens) : Option Program := do
  let p ← Classes.WithComputed.parse ts
  let fs ← projected p
  if fs = names ts ∧ fs ≠ [] then some p else none

theorem parse_iff {ts p} : parse ts = some p ↔
    Classes.WithComputed.parse ts = some p ∧ projected p = some (names ts) ∧ names ts ≠ [] := by
  constructor
  · intro ok
    obtain ⟨_,syntaxResult,r⟩ := splitBind ok
    obtain ⟨fs,keys,r⟩ := splitBind r
    split at r
    next valid =>
      cases r
      rw [valid.1] at keys
      exact ⟨syntaxResult,keys,valid.1 ▸ valid.2⟩
    next => cases r
  · rintro ⟨parsed,keys,ne⟩
    rw [parse,parsed]
    dsimp only [Bind.bind,Option.bind]
    rw [keys]
    dsimp only
    exact ite_eq_left ⟨rfl,ne⟩

/-- A key-only use first converts the callable using its original
source. The object itself is not retained or invoked. -/
theorem source_key (g : Global) (f : SourceFunction) :
    AsyncSourceText.stringify (.literal f.spelling) = some f.spelling ∧
    Expression.eval g (.functionKey f) = some (.text f.spelling,g) ∧
    ∀ explicit, referenceKey (.text f.spelling) explicit = keyOf (.text f.spelling) :=
  ⟨rfl,rfl,fun explicit => Classes.WithComputed.explicit_string _ explicit⟩

theorem direct (s : State) (target : Receiver) (f : SourceFunction) (op : Access) :
    observe s (.access target (.functionKey f) true op) =
      observe s (.access target (.functionKey f) false op) :=
  Classes.WithComputed.explicit_key_same ..

end JsProof.Test262.ComputedAsync
