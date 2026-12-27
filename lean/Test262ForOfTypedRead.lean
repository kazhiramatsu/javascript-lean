import Test262ForOfTypedRun

/-!
One typed-array constructor reads a literal list in order. The body
compares the current element, shifts four expected locals left, optionally
writes an exact numeric element through a literal index, and increments
the counter. The entire Script is consumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Typed
open JsProof.Objects.DataViews (Bytes)
open JsProof.Objects.TypedArrays (Fixed SetRead)
open ByteConversions (Field)
open TypedArrayConversion (element signature)
open TypedArrayInstances (initial)

open AsyncFromSync (take)
open JsProof.Test262.Runtime (Lexeme)
open GeneratorMeta (unpack)

def choose (name : String) : List Field → Option Field
  | [] => none
  | f :: fs => if (element f).name = name then some f else choose name fs

theorem chosen {name : String} {fs f} (ok : choose name fs = some f) :
    (element f).name = name := by
  induction fs with
  | nil => cases ok
  | cons x xs ih =>
    rw [choose] at ok
    by_cases eq : (element x).name = name
    · rw [ite_eq_left eq] at ok
      cases ok
      exact eq
    · rw [ite_eq_right eq] at ok
      exact ih ok

def field : Reader Field
  | ⟨.word x,_⟩ :: ts => do
    let f ← choose x (TypedArrayConversion.fields false)
    pure (f,ts)
  | _ => none

theorem name {ts f tail} (ok : field ts = some (f,tail)) :
    ∃ line, ts = ⟨.word (element f).name,line⟩ :: tail := by
  cases ts with
  | nil => cases ok
  | cons token rest =>
    cases token with
    | mk x line =>
      cases x with
      | word ctor =>
        rw [field] at ok
        obtain ⟨f,read,ok⟩ := unpack ok
        cases ok
        exact ⟨line,by rw [chosen read]⟩
      | _ => cases ok

def declared (x : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← take [.word "var",.word x,.eq] ts
  let (n,ts) ← smallNumber ts
  pure (n,← semi ts)

def assignment (ts : Tokens) : Option (Option Edit × Tokens) := do
  match take [.word "array",.lb] ts with
  | none => pure (none,ts)
  | some more =>
    let (i,ts) ← smallNumber more
    let (n,ts) ← smallNumber (← take [.rb,.eq] ts)
    pure (some ⟨i,n⟩,← semi ts)

def shift : List Lexeme :=
  [.word "first",.eq,.word "second",.semi,
   .word "second",.eq,.word "third",.semi,
   .word "third",.eq,.word "fourth",.semi,
   .word "fourth",.eq,.word "null",.semi]

def decode (ts : Tokens) : Option Program := do
  let ts ← initializeVar "iterationCount" (.number 0) ts
  let ts ← take [.word "var",.word "array",.eq,.word "new"] ts
  let (f,ts) ← field ts
  let (a,ts) ← smallNumber (← take [.lp,.lb] ts)
  let (b,ts) ← smallNumber (← take [.comma] ts)
  let (c,ts) ← smallNumber (← take [.comma] ts)
  let (d,ts) ← smallNumber (← take [.comma] ts)
  let (x,ts) ← declared "first" (← take [.rb,.rp,.semi] ts)
  let (y,ts) ← declared "second" ts
  let (z,ts) ← declared "third" ts
  let (w,ts) ← declared "fourth" ts
  let ts ← head "x" "array" ts
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word "x",.comma,
    .word "first",.rp,.semi] ts
  let (edit,ts) ← assignment (← take shift ts)
  let ts ← addOne "iterationCount" ts
  let (n,[]) ← assertion "iterationCount" (← take [.rc] ts) | none
  pure ⟨f,[a,b,c,d],[x,y,z,w],edit,n⟩

def read (ts : Tokens) : Option Program := do
  let p ← decode ts
  guard (p.values.length = 4 ∧ p.expected.length = 4)
  pure p

theorem four {ts p} (yes : read ts = some p) :
    p.values.length = 4 ∧ p.expected.length = 4 := by
  rw [read] at yes
  obtain ⟨program,_,yes⟩ := unpack yes
  by_cases eq : program.values.length = 4 ∧ program.expected.length = 4
  · rw [guard,ite_eq_left eq] at yes
    cases yes
    exact eq
  · rw [guard,ite_eq_right eq] at yes
    cases yes

def profile : Profile Program (Final State) := ⟨read,Program.eval,Program.valid⟩

end JsProof.Test262.ForOf.Typed
