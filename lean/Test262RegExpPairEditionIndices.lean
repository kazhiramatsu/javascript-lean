import Test262RegExpPairEditionCall

/-! A single dot, optionally captured. Since the capture surrounds
the entire matcher its internal start is the current code point's first
unit. This remains true when ES2025 uses the trailing unit for match 0. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPairEdition
open Objects
open StringScripts (World)
open RegExpSteps (ops)
open RegExpPair (Position Interior locateAt locate_iff)
open RegExpUnicode (Edition)
open RegExpIndices (Span attach Attached)

def ranges (book : Edition) (x : Position) (group : Bool) : List (Option Span) :=
  some ⟨x.beginning book,x.finish⟩ :: (if group then [some ⟨x.base,x.finish⟩] else [])

theorem changed (x : Position) :
    ranges .ecma2025 x true =
      [some ⟨x.base+1,x.finish⟩,some ⟨x.base,x.finish⟩] ∧
    ranges .pairStart x true =
      [some ⟨x.base,x.finish⟩,some ⟨x.base,x.finish⟩] := ⟨rfl,rfl⟩

def decorate (book : Edition) (p : Input) (x : Position) (j : ObjectId) (u : World) :=
  if p.indices then attach ops.arrayPrototype p.subject j (ranges book x p.group) u else some u

def Decorated (book : Edition) (p : Input) (x : Position) (j : ObjectId) (u t : World) :=
  if p.indices then Attached ops.arrayPrototype p.subject j (ranges book x p.group) u t else u = t

theorem decorated (ok : decorate book p x j u = some t) : Decorated book p x j u t := by
  rw [decorate] at ok
  rw [Decorated]
  split at ok
  next yes => rw [ite_eq_left yes];exact RegExpIndices.attached ok
  next no => rw [ite_eq_right no];exact Option.some.inj ok

def finish (book : Edition) (p : Input) (x : Position) (i : ObjectId)
    (u : World) : Option (ObjectId × World) := do
  let r := some (x.hit p.subject book p.group)
  let (.normal (some j),v) ← RegExpCore.commit ops p.form.code p.subject i r u | none
  return (j,← decorate book p x j v)

def Finished (book : Edition) (p : Input) (x : Position) (i : ObjectId) (u : World)
    (j : ObjectId) (t : World) :=
  ∃ v, RegExpCore.Committed ops p.form.code p.subject i (some (x.hit p.subject book p.group)) u
    (.normal (some j),v) ∧ Decorated book p x j v t

theorem finished (ok : finish book p x i u = some (j,t)) : Finished book p x i u j t := by
  dsimp only [finish] at ok
  obtain ⟨⟨result,v⟩,commit,rest⟩ := Assign.bind_some_iff.mp ok
  cases result with
  | typeError | throwValue => cases rest
  | normal answer =>
    cases answer with
    | none => cases rest
    | some a =>
      obtain ⟨w,extra,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      have small : p.form.code.captures < Arrays.maxLength := by
        dsimp only [RegExpPair.Form.code]
        split <;> decide
      exact ⟨v,(RegExpCore.commit_iff small).mp commit,decorated extra⟩

end JsProof.Test262.RegExpPairEdition
