import Test262ModuleAsyncLex
import Test262DynamicArgumentLoad

/-!
A complete generator declaration with a delegated dense array in the specifier position. Preserve the line delimiter before * and require at least one string literal. The reader accepts neither an invocation nor a trailing statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicYieldStar
open Values
open JsProof.Test262.Runtime (Tokens)
open ModuleAsync.Read (take name)
open Objects.Assign (bind_some_iff)

structure Declaration where
  binding : String
  items : List Text
  deriving Repr

def elements : Tokens → Option (List Text × Tokens)
  | ⟨.str x,_⟩ :: ⟨.rb,_⟩ :: ts => some ([x],ts)
  | ⟨.str x,_⟩ :: ⟨.comma,_⟩ :: ts => do
    let (xs,more) ← elements ts
    pure (x::xs,more)
  | _ => none

inductive ArrayTail : Tokens → List Text → Tokens → Prop where
  | last {x l k ts} : ArrayTail (⟨.str x,l⟩ :: ⟨.rb,k⟩ :: ts) [x] ts
  | cons {x l k ts xs more} : ArrayTail ts xs more →
      ArrayTail (⟨.str x,l⟩ :: ⟨.comma,k⟩ :: ts) (x::xs) more

theorem array_read {ts xs tail} (ok : elements ts = some (xs,tail)) :
    ArrayTail ts xs tail := by
  induction ts using elements.induct generalizing xs with
  | case1 => cases ok; exact .last
  | case2 _ _ _ _ ih =>
    rw [elements] at ok
    obtain ⟨⟨ys,more⟩,done,ok⟩ := bind_some_iff.mp ok
    cases ok
    exact .cons (ih done)
  | case3 => rw [elements] at ok; cases ok; all_goals assumption

theorem ArrayTail.reads {ts xs tail} (h : ArrayTail ts xs tail) :
    elements ts = some (xs,tail) ∧ xs ≠ [] := by
  induction h with
  | last => exact ⟨rfl,by intro e;cases e⟩
  | cons _ ih =>
    refine ⟨?_,by intro e;cases e⟩
    rw [elements,ih.1]
    rfl

def head (ts : Tokens) : Option (String × Tokens) := do
  let (f,t) ← name (← take [.word "function",.star] ts)
  let t ← take [.lp,.rp,.lc,.word "import",.lp,.word "yield"] t
  let ⟨.star,false⟩ :: ⟨.lb,_⟩ :: t := t | none
  pure (f,t)

def parse (ts : Tokens) : Option Declaration := do
  let (f,t) ← head ts
  let (items,t) ← elements t
  let [] ← take [.rp,.semi,.rc] t | none
  pure ⟨f,items⟩

def read (strict : Bool) (source : String) := Runtime.tokenize strict source >>= parse

structure Parsed (strict : Bool) (source : String) (d : Declaration) : Prop where
  result : read strict source = some d
  body : ∃ ts t u, Runtime.Lex.Scanned true true (bytes source) ts ∧
    head ts = some (d.binding,t) ∧ ArrayTail t d.items u ∧ take [.rp,.semi,.rc] u = some []
  nonempty : d.items ≠ []

theorem parsed {source d} (h : read false source = some d) (strict : Bool) :
    Parsed strict source d := by
  obtain ⟨ts,raw,ok⟩ := bind_some_iff.mp h
  have same : Runtime.tokenize strict source = some ts := by
    cases strict with
    | false => exact raw
    | true => exact (Runtime.tokenize_strict _).trans raw
  have result : read strict source = some d := bind_some_iff.mpr ⟨_,same,ok⟩
  unfold parse at ok
  obtain ⟨⟨f,t⟩,decl,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨xs,u⟩,elems,ok⟩ := bind_some_iff.mp ok
  obtain ⟨rest,close,ok⟩ := bind_some_iff.mp ok
  cases rest with
  | cons => cases ok
  | nil =>
    cases ok
    have arr := array_read elems
    exact ⟨result,⟨ts,t,u,Runtime.tokenize_sound same,decl,arr,close⟩,arr.reads.2⟩

end JsProof.Test262.DynamicYieldStar
