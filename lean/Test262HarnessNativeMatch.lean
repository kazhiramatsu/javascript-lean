import Test262HarnessNativeCursor

/-!
ASCII identifier, optional accessor and computed name, then parameter nesting and the five body tokens plus the final brace. Acceptance requires reaching the end. This is the test helper's algorithm, not an ECMAScript native syntax grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessNative
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def start (c : Nat) := AsyncRendering.letter c || c == 95 || c == 36

def rest (c : Nat) := start c || (48 ≤ c && c ≤ 57)

def name (s : Text) : Text × Text :=
  match s with
  | [] => ([],[])
  | u::tail =>
    if start u then (u::tail.takeWhile rest,tail.dropWhile rest) else ([],s)

def word (w : String) (s : Text) : Option Text := do
  let (hit,t) := name (← trivia .plain s)
  guard (hit == ascii w)
  pure t

def symbol (u : Nat) (s : Text) : Option Text := do
  let v::t ← trivia .plain s | none
  guard (u == v)
  pure t

def accessor (s : Text) : Option Text := do
  let front ← trivia .plain s
  let (hit,t) := name front
  if hit == ascii "get" || hit == ascii "set" then return t
  pure front

def finishKey (xs : Text) : Option Text :=
  match xs with
  | 91::tail => stumble 91 93 tail
  | _ => some xs

def consume : Text × Text → Option Text
  | ([],t) => finishKey t
  | (_::_,t) => some t

def entry (s : Text) : Option Text := do
  let front ← trivia .plain s
  consume (name front)

inductive KeyRead : Text × Text → Text → Prop where
  | identifier : KeyRead (x::xs,t) t
  | computed (endKey : Match 91 93 0 xs t) : KeyRead ([],91::xs) t
  | omitted (no : ∀ xs, t ≠ 91::xs) : KeyRead ([],t) t

theorem consume_iff : consume args = some t ↔ KeyRead args t := by
  constructor
  · intro ok
    obtain ⟨hit,xs⟩ := args
    cases hit with
    | cons => cases ok; exact .identifier
    | nil =>
      cases xs with
      | nil => cases ok; exact .omitted (by intro xs bad;cases bad)
      | cons u xs =>
        by_cases h : u = 91
        · subst u;exact .computed (stumble_iff.mp ok)
        · have eq : finishKey (u::xs) = some (u::xs) := by
            rw [finishKey]
            intro tail same; cases same; exact h rfl
          rw [consume,eq] at ok
          cases ok;exact .omitted (by intro ys bad;cases bad;exact h rfl)
  · intro ok
    cases ok with
    | identifier => rfl
    | computed endKey => exact stumble_iff.mpr endKey
    | omitted no =>
      rw [consume,finishKey]
      exact no

def Entry (s t : Text) :=
  ∃ front, trivia .plain s = some front ∧ KeyRead (name front) t

theorem entry_iff : entry s = some t ↔ Entry s t := by
  rw [entry]
  constructor
  · intro ok
    obtain ⟨front,clean,tail⟩ := Assign.bind_some_iff.mp ok
    exact ⟨front,clean,consume_iff.mp tail⟩
  · rintro ⟨front,clean,read⟩
    exact Assign.bind_some_iff.mpr ⟨front,clean,consume_iff.mpr read⟩

def suffix (s : Text) : Option Text := do
  let s ← symbol 123 s
  let s ← symbol 91 s
  let s ← word "native" s
  let s ← word "code" s
  let s ← symbol 93 s
  let s ← symbol 125 s
  trivia .plain s

def check (s : Text) : Option Text := do
  let s ← word "function" s
  let s ← accessor s
  let s ← entry s
  let s ← symbol 40 s
  let s ← stumble 40 41 s
  suffix s

def Matched (s : Text) :=
  ∃ a b c d e, word "function" s = some a ∧ accessor a = some b ∧ Entry b c ∧
    symbol 40 c = some d ∧ Match 40 41 0 d e ∧ suffix e = some []

theorem check_iff : check s = some [] ↔ Matched s := by
  rw [check]
  constructor
  · intro ok
    obtain ⟨a,first,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨b,second,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨c,key,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨d,left,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨e,right,done⟩ := Assign.bind_some_iff.mp ok
    exact ⟨a,b,c,d,e,first,second,entry_iff.mp key,left,stumble_iff.mp right,done⟩
  · rintro ⟨a,b,c,d,e,first,second,key,left,right,done⟩
    simp only [first,second,entry_iff.mpr key,left,stumble_iff.mpr right,done,
      Option.bind_eq_bind,Option.bind_some]

def accepts (s : Text) := decide (check s = some [])

theorem accepts_iff : accepts s = true ↔ Matched s := decide_eq_true_eq.to_iff.trans check_iff

theorem witness (n : AsyncRendering.Name) (p : AsyncRendering.Parameters) :
    let s := (AsyncRendering.Form.mk n p).print
    accepts s = AsyncRendering.accepts s := by
  cases p <;> cases n <;> first | rfl | rename_i b; cases b <;> rfl

end JsProof.Test262.HarnessNative
