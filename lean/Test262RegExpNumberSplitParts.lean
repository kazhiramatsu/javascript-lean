import Test262RegExpNumberSplitRun

/-! Keep RoundMV and shortest decimal formatting out of the
sticky matcher loop during kernel replay. The checkpoint is
untrusted. It must be the exact binary64 and the exact text that
the same primitive argument produces at every possible entry heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpNumberSplit
open Objects
open StringScripts (World)
open Values (Text Number)
open RegExpTextSeparator (Source make split ops request library)
open RegExpContext (Literal)
open Strings.Protocol (getV)

structure Checkpoint where
  value : Number
  text : Text
  deriving Lean.ToExpr

def format (a : Program) : Option Checkpoint := do
  let n ← prepare a.numeric
  return ⟨n,NumberText.spelling n⟩

def rest (a : Program) (c : Checkpoint) : Option Bool := do
  let (p,i,r) ← make a.re initial
  let h ← loan r.heap
  let t ← RegExpTextSeparator.lookup h (receiver c.value)
  let lim ← limit t a.code
  let (array,u) ← split {r with heap := t} a.re p i (.primitive (.text c.text)) lim
  return RegExpMatch.resolve u (observations array a.expected)

theorem allowed (ok : prepare l = some n) :
    Strings.allowed (NumberText.spelling n) = true := by
  obtain ⟨x,_,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨s,rendered,tail⟩ := Assign.bind_some_iff.mp next
  split at tail
  next small =>
    cases tail
    rw [(NumberText.render_iff.mp rendered).1]
    exact small
  next => cases tail

theorem transferred (ok : prepare l = some n) (scope : StringFlags.Scope)
    (x : Source) (p : Literal) (h : World) (i : ObjectId) (lim : Objects.Value) :
    RegExpSplit.run (ops scope x p) h (.object i) (receiver n) lim =
    RegExpSplit.run (ops scope x p) h (.object i) (.primitive (.text (NumberText.spelling n))) lim := by
  have first : Strings.toText (ops scope x p).realm.strings h (receiver n) =
      some (.normal (NumberText.spelling n),h) := (prepared ok).text scope h
  rw [RegExpSplit.run,RegExpSplit.run,RegExpSplit.enter,RegExpSplit.enter,first,
    Strings.MatchCreation.primitive (allowed ok)]

theorem exchanged (ok : prepare l = some n) (r : StringFlags.Realm)
    (x : Source) (p : Literal) (i : ObjectId) (lim : Objects.Value) :
    split r x p i (receiver n) lim =
      split r x p i (.primitive (.text (NumberText.spelling n))) lim := by
  let v := Objects.Value.primitive (.text (NumberText.spelling n))
  let op := library r.scope x p
  have same : getV op r.heap (request (receiver n) i lim) =
      getV op r.heap (request v i lim) := rfl
  unfold RegExpTextSeparator.split
  rw [ite_eq_right (by intro bad;cases bad),ite_eq_right (by intro bad;cases bad),same]
  cases got : getV op r.heap (request v i lim) with
  | none => rfl
  | some pair =>
    obtain ⟨ans,u⟩ := pair
    cases ans with
    | throwValue | typeError => rfl
    | normal method =>
      dsimp only [Bind.bind,Option.bind]
      rw [transferred ok]

theorem stages (one : format a = some c) (two : rest a c = some true) :
    check a = true := by
  obtain ⟨n,hit,done⟩ := Assign.bind_some_iff.mp one
  cases done
  obtain ⟨⟨p,i,r⟩,new,tail⟩ := Assign.bind_some_iff.mp two
  obtain ⟨h,copy,next⟩ := Assign.bind_some_iff.mp tail
  apply decide_eq_true
  rw [run,new]
  dsimp only [Bind.bind,Option.bind]
  rw [copy]
  dsimp only [Option.bind]
  rw [hit]
  dsimp only [Option.bind]
  obtain ⟨t,read,more⟩ := Assign.bind_some_iff.mp next
  obtain ⟨lim,bound,afterLimit⟩ := Assign.bind_some_iff.mp more
  rw [read]
  dsimp only [Option.bind]
  rw [bound]
  dsimp only [Option.bind]
  rw [exchanged hit]
  exact afterLimit

end JsProof.Test262.RegExpNumberSplit
