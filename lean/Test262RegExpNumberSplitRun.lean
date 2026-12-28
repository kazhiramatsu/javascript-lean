import Test262RegExpNumberSplitLoan

/-! Relate all permitted decimal roundings to the very same
ToString operation used by the RegExp splitter. Observe the result
through ordinary [[Get]] on its constructor, length and each element. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpNumberSplit
open Objects
open StringScripts (World getter)
open Values (Text Number)
open RegExpTextSeparator (Source make Created created split Applied applied)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpOperand (arrayCtor)
open RegExpContext (Literal)

structure Program where
  re : Source
  numeric : RoundMV.Literal
  code : Option Text
  expected : List Text
  deriving Lean.ToExpr

def entries (i n : Nat) : List Text → List Lookup
  | [] => []
  | s :: rest => ⟨i,Assign.indexKey n,.primitive (.text s)⟩ :: entries i (n+1) rest

def observations (i : ObjectId) (expect : List Text) : List Lookup :=
  [⟨i,SpeciesConstructor.ctorKey,.object arrayCtor⟩,⟨globalId,key "Array",.object arrayCtor⟩,
   ⟨i,Assign.lengthKey,.primitive (.number (.ofNat expect.length))⟩] ++ entries i 0 expect

def prepare (l : RoundMV.Literal) : Option Number := do
  let n ← RoundMV.evaluate l
  let s ← NumberText.render n
  if Strings.allowed s then return n else none

structure Numeric (l : RoundMV.Literal) (n : Number) : Prop where
  stable : RoundMV.Stable l n
  decimal : NumericText.toNumber (NumberText.spelling n) = some (NumberText.canonical n)
  text : ∀ (scope : StringFlags.Scope) h, Strings.toText (StringFlags.ops scope).strings h
    (receiver n) = some (.normal (NumberText.spelling n),h)

theorem prepared (ok : prepare l = some n) : Numeric l n := by
  obtain ⟨x,hit,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨s,rendered,tail⟩ := Assign.bind_some_iff.mp next
  split at tail
  next small =>
    cases tail
    obtain ⟨rfl,roundtrip⟩ := NumberText.render_iff.mp rendered
    refine ⟨RoundMV.evaluate_iff.mp hit,roundtrip,?_⟩
    intro scope h
    apply Strings.coerce_iff.mpr
    apply Strings.Coerced.value (x := receiver n) (Conversion.Exotic.run_iff.mp rfl)
    change (NumberText.render n >>= fun str =>
      if Strings.allowed str then some (Objects.Completion.normal str) else none) = _
    rw [rendered]
    exact ite_eq_left small
  next => cases tail

theorem all_choices (ok : Numeric l n) (picked : RoundMV.Choice l.coefficient m)
    (value : RoundMV.rounded l m y) (x : Source) (p : Literal) (scope : StringFlags.Scope)
    (h : World) : Strings.toText (RegExpTextSeparator.ops scope x p).realm.strings h
      (receiver y) = some (.normal (NumberText.spelling n),h) := by
  rw [RoundMV.choice_unique ok.stable picked value]
  exact ok.text scope h

def run (a : Program) : Option Bool := do
  let (p,i,r) ← make a.re initial
  let h ← loan r.heap
  let n ← prepare a.numeric
  let t ← RegExpTextSeparator.lookup h (receiver n)
  let lim ← limit t a.code
  let (array,u) ← split {r with heap := t} a.re p i (receiver n) lim
  return resolve u (observations array a.expected)

def check (a : Program) := decide (run a = some true)

def Verified (a : Program) :=
  ∃ p i r h n t lim array u, Created a.re initial p i r ∧ Borrowed r.heap h ∧
    Numeric a.numeric n ∧
    Get getter h 10 StringSplit.splitKey (receiver n) 3
      (.normal (.object RegExpTextSeparator.methodId),t) ∧ Limit t a.code lim ∧
    Applied {r with heap := t} a.re p i (receiver n) lim array u ∧
    Resolved u (observations array a.expected)

theorem verified (ok : check a = true) : Verified a := by
  obtain ⟨⟨p,i,r⟩,new,rest⟩ := Assign.bind_some_iff.mp (of_decide_eq_true ok)
  obtain ⟨h,copy,next⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨n,number,afterNumber⟩ := Assign.bind_some_iff.mp next
  obtain ⟨t,read,afterRead⟩ := Assign.bind_some_iff.mp afterNumber
  obtain ⟨lim,bound,afterBound⟩ := Assign.bind_some_iff.mp afterRead
  obtain ⟨⟨array,u⟩,done,expected⟩ := Assign.bind_some_iff.mp afterBound
  exact ⟨p,i,r,h,n,t,lim,array,u,created new,borrowed copy,prepared number,called read,limited bound,
    applied done,resolved (Option.some.inj expected)⟩

end JsProof.Test262.RegExpNumberSplit
